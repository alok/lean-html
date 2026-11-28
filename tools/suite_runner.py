#!/usr/bin/env python3
"""Official `html5lib/html5lib-tests` conformance runner & oracle benchmark.

Evaluates WHATWG HTML5 parsers on:
  1. **Tree Construction (`tree-construction/*.dat`)**: 1,792 non-scripted official
     document + fragment tests (1,600 full-doc + 192 fragment; 1,796 incl. 4 live-JS
     `scripted/` cases) covering adoption agency, foster parenting, SVG/MathML foreign
     content, `<template>`, RCDATA/RAWTEXT/script, tables, and quirks modes.
  2. **Tokenizer (`tokenizer/*.test`)**: 6,810 official WHATWG tokenizer cases
     (named/numeric entities, Windows-1252 remapping, script/RCDATA/RAWTEXT, bogus
     comments, CDATA, Unicode edge cases).
  3. **Real-World HTML Corpus (`--check-real-world`)**: 9 real HTML documents
     (6 from `alok/alok.github.io` + 3 curated MathML/SVG/adoption/foster docs)
     differentially checked against `parse5 8.1.1`.

Usage:
  cd tools && uv run suite_runner.py --benchmark-oracles
  cd tools && uv run suite_runner.py --engine parse5 --mode all --check-real-world
  cd tools && uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/html-cli --mode all
"""

from __future__ import annotations

import argparse
import difflib
import json
import sys
import time
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from oracle import (
    HtmlEngine,
    Parse5Engine,
    TokenRequest,
    TreeRequest,
    make_engine,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
H5_TESTS_DIR = REPO_ROOT / "test-data" / "html5lib-tests"
REAL_WORLD_DIR = REPO_ROOT / "test-data" / "real-world"


@dataclass(frozen=True)
class TreeCase:
    case_id: str
    file_name: str
    data: str
    expected_tree: str
    fragment: str | None
    scripting: bool


@dataclass(frozen=True)
class TokenizerCase:
    case_id: str
    file_name: str
    description: str
    data: str
    state: str
    last_start_tag: str | None
    expected_tokens: list[Any]


@dataclass
class FailureRecord:
    case_id: str
    kind: str  # tree_mismatch, token_mismatch, error, crash, timeout
    file_name: str
    input_len: int
    data_repr: str
    detail: str


def load_tree_cases(
    h5_dir: Path,
    *,
    include_scripted: bool = False,
    file_filter: str | None = None,
    case_filters: set[str] | None = None,
) -> list[TreeCase]:
    tree_dir = h5_dir / "tree-construction"
    if not tree_dir.is_dir():
        raise FileNotFoundError(
            f"html5lib-tests/tree-construction not found at {tree_dir}. Run `uv run fetch_corpus.py`."
        )
    cases: list[TreeCase] = []
    for dat_path in sorted(tree_dir.rglob("*.dat")):
        rel = dat_path.relative_to(tree_dir)
        in_scripted = "scripted" in rel.parts
        if in_scripted and not include_scripted:
            continue
        fname = str(rel)
        if file_filter and file_filter.lower() not in fname.lower():
            continue

        # Preserve literal \r bytes! Split strictly on \n per html5lib-tests README.
        raw = dat_path.read_bytes().decode("utf-8", errors="surrogateescape")
        lines = raw.split("\n")
        cur_data: list[str] | None = None
        cur_doc: list[str] = []
        cur_frag: str | None = None
        cur_script: bool | None = None
        section: str | None = None
        file_idx = 0

        def flush() -> None:
            nonlocal cur_data, cur_doc, cur_frag, cur_script, file_idx
            if cur_data is None:
                return
            while cur_doc and cur_doc[-1] == "":
                cur_doc.pop()
            cid = f"{fname}#{file_idx}"
            file_idx += 1
            if not case_filters or cid in case_filters:
                cases.append(
                    TreeCase(
                        case_id=cid,
                        file_name=fname,
                        data="\n".join(cur_data),
                        expected_tree="\n".join(cur_doc),
                        fragment=cur_frag,
                        scripting=cur_script if cur_script is not None else in_scripted,
                    )
                )
            cur_data = None
            cur_doc = []
            cur_frag = None
            cur_script = None

        for line in lines:
            if line == "#data":
                flush()
                cur_data = []
                section = "data"
            elif line in ("#errors", "#new-errors"):
                section = "errors"
            elif line == "#document-fragment":
                section = "fragment"
            elif line == "#script-on":
                cur_script = True
                section = None
            elif line == "#script-off":
                cur_script = False
                section = None
            elif line == "#document":
                section = "document"
            elif cur_data is not None:
                if section == "data":
                    cur_data.append(line)
                elif section == "fragment":
                    cur_frag = line.strip()
                    section = None
                elif section == "document":
                    cur_doc.append(line)
        flush()
    return cases


def _unescape_double_escaped(s: str) -> str:
    """Decode html5lib tokenizer `doubleEscaped` `\\uXXXX` escapes safely."""
    out: list[str] = []
    i = 0
    n = len(s)
    while i < n:
        if s[i] == "\\" and i + 5 < n and s[i + 1] == "u":
            hex_part = s[i + 2 : i + 6]
            try:
                out.append(chr(int(hex_part, 16)))
                i += 6
                continue
            except ValueError:
                pass
        out.append(s[i])
        i += 1
    return "".join(out)


def _decode_tok_val(v: Any, double_escaped: bool) -> Any:
    if not double_escaped:
        return v
    if isinstance(v, str):
        return _unescape_double_escaped(v)
    if isinstance(v, list):
        return [_decode_tok_val(x, True) for x in v]
    if isinstance(v, dict):
        return {
            _unescape_double_escaped(k): _decode_tok_val(val, True)
            for k, val in v.items()
        }
    return v


def _has_lone_surrogate(obj: Any) -> bool:
    if isinstance(obj, str):
        return any(0xD800 <= ord(ch) <= 0xDFFF for ch in obj)
    if isinstance(obj, list):
        return any(_has_lone_surrogate(x) for x in obj)
    if isinstance(obj, dict):
        return any(_has_lone_surrogate(k) or _has_lone_surrogate(v) for k, v in obj.items())
    return False


def load_tokenizer_cases(
    h5_dir: Path,
    *,
    file_filter: str | None = None,
    skip_surrogates: bool = True,
) -> tuple[list[TokenizerCase], int]:
    tok_dir = h5_dir / "tokenizer"
    if not tok_dir.is_dir():
        raise FileNotFoundError(f"html5lib-tests/tokenizer not found at {tok_dir}")
    cases: list[TokenizerCase] = []
    skipped_surrogates = 0
    for test_path in sorted(tok_dir.glob("*.test")):
        fname = test_path.name
        if fname == "xmlViolation.test":
            continue  # XML-coercion mode, not standard HTML5
        if file_filter and file_filter.lower() not in fname.lower():
            continue
        doc = json.loads(test_path.read_text(encoding="utf-8"))
        entries = doc.get("tests", [])
        for idx, entry in enumerate(entries):
            double_esc = bool(entry.get("doubleEscaped", False))
            inp = _decode_tok_val(str(entry["input"]), double_esc)
            expected = _decode_tok_val(entry["output"], double_esc)
            if skip_surrogates and (_has_lone_surrogate(inp) or _has_lone_surrogate(expected)):
                skipped_surrogates += 1
                continue
            states = entry.get("initialStates") or ["Data state"]
            last_start = entry.get("lastStartTag")
            desc = str(entry.get("description", ""))
            for st in states:
                cid = f"{fname}#{idx}[{st}]"
                cases.append(
                    TokenizerCase(
                        case_id=cid,
                        file_name=fname,
                        description=desc,
                        data=str(inp),
                        state=str(st),
                        last_start_tag=str(last_start) if last_start is not None else None,
                        expected_tokens=list(expected),
                    )
                )
    return cases, skipped_surrogates


def _coalesce_char_tokens(tokens: list[Any]) -> list[Any]:
    out: list[Any] = []
    for tok in tokens:
        if (
            isinstance(tok, list)
            and len(tok) == 2
            and tok[0] == "Character"
            and out
            and isinstance(out[-1], list)
            and len(out[-1]) == 2
            and out[-1][0] == "Character"
        ):
            out[-1] = ["Character", str(out[-1][1]) + str(tok[1])]
        else:
            out.append(tok)
    return out


def _diff_text(expected: str, actual: str) -> str:
    diff = list(
        difflib.unified_diff(
            expected.splitlines(),
            actual.splitlines(),
            fromfile="expected",
            tofile="actual",
            lineterm="",
        )
    )
    if len(diff) > 14:
        diff = diff[:14] + [f"... ({len(diff) - 14} more lines)"]
    return "\n".join(diff)


def evaluate_trees(
    engine: HtmlEngine, cases: list[TreeCase], *, timeout_s: float = 30.0
) -> tuple[int, int, float, dict[str, int], list[FailureRecord]]:
    eligible = [c for c in cases if (c.fragment is None or engine.supports_fragments)]
    reqs = [
        TreeRequest(
            case_id=c.case_id, html=c.data, fragment=c.fragment, scripting=c.scripting
        )
        for c in eligible
    ]
    t0 = time.perf_counter()
    results = engine.parse_trees_batch(reqs, timeout_s=timeout_s)
    elapsed = time.perf_counter() - t0

    passed = 0
    by_file: Counter[str] = Counter()
    failures: list[FailureRecord] = []
    for c in eligible:
        r = results[c.case_id]
        if r.ok and r.tree == c.expected_tree:
            passed += 1
        else:
            by_file[c.file_name] += 1
            kind = "crash" if r.crashed else "timeout" if r.timed_out else "error" if not r.ok else "tree_mismatch"
            detail = r.error if not r.ok else _diff_text(c.expected_tree, r.tree)
            failures.append(
                FailureRecord(
                    case_id=c.case_id,
                    kind=kind,
                    file_name=c.file_name,
                    input_len=len(c.data),
                    data_repr=repr(c.data)[:140],
                    detail=detail,
                )
            )
    failures.sort(key=lambda f: (f.input_len, f.case_id))
    return passed, len(eligible), elapsed, dict(by_file.most_common()), failures


def evaluate_tokens(
    engine: HtmlEngine, cases: list[TokenizerCase], *, timeout_s: float = 30.0
) -> tuple[int, int, float, dict[str, int], list[FailureRecord]]:
    reqs = [
        TokenRequest(
            case_id=c.case_id,
            html=c.data,
            state=c.state,
            last_start_tag=c.last_start_tag,
        )
        for c in cases
    ]
    t0 = time.perf_counter()
    results = engine.tokenize_batch(reqs, timeout_s=timeout_s)
    elapsed = time.perf_counter() - t0

    passed = 0
    by_file: Counter[str] = Counter()
    failures: list[FailureRecord] = []
    for c in cases:
        r = results[c.case_id]
        exp = _coalesce_char_tokens(c.expected_tokens)
        got = _coalesce_char_tokens(r.tokens) if r.ok else []
        if r.ok and got == exp:
            passed += 1
        else:
            by_file[c.file_name] += 1
            kind = "crash" if r.crashed else "timeout" if r.timed_out else "error" if not r.ok else "token_mismatch"
            detail = (
                r.error
                if not r.ok
                else f"expected: {json.dumps(exp, ensure_ascii=False)[:180]}\nactual:   {json.dumps(got, ensure_ascii=False)[:180]}"
            )
            failures.append(
                FailureRecord(
                    case_id=c.case_id,
                    kind=kind,
                    file_name=c.file_name,
                    input_len=len(c.data),
                    data_repr=repr(c.data)[:140],
                    detail=detail,
                )
            )
    failures.sort(key=lambda f: (f.input_len, f.case_id))
    return passed, len(cases), elapsed, dict(by_file.most_common()), failures


def check_real_world_html(engine: HtmlEngine, oracle: HtmlEngine) -> bool:
    paths: list[Path] = []
    for sub in ("alok-html", "documents"):
        d = REAL_WORLD_DIR / sub
        if d.is_dir():
            paths.extend(sorted(d.glob("*.html")))
    if not paths:
        print("[warn] No real-world HTML files found under test-data/real-world/")
        return True

    reqs = [
        TreeRequest(
            case_id=str(p.relative_to(REAL_WORLD_DIR)),
            html=p.read_text(encoding="utf-8", errors="replace"),
            fragment=None,
            scripting=False,
        )
        for p in paths
    ]
    t0 = time.perf_counter()
    ores = oracle.parse_trees_batch(reqs)
    tres = engine.parse_trees_batch(reqs)
    dt = time.perf_counter() - t0

    matched = 0
    diffs: list[str] = []
    for r in reqs:
        o, t = ores[r.case_id], tres[r.case_id]
        if o.ok and t.ok and o.tree == t.tree:
            matched += 1
        else:
            diffs.append(
                f"  - {r.case_id}: ok=(oracle={o.ok}, target={t.ok}) "
                + (t.error[:100] if not t.ok else _diff_text(o.tree, t.tree).splitlines()[0] if o.tree != t.tree else "")
            )
    print(f"\n=== Real-World HTML Corpus Check ({len(reqs)} files, {dt:.2f}s) ===")
    print(f"  Matched oracle ({oracle.name}): {matched}/{len(reqs)}")
    for msg in diffs[:10]:
        print(msg)
    return matched == len(reqs)


def run_oracle_benchmark(
    tree_cases: list[TreeCase], tok_cases: list[TokenizerCase]
) -> int:
    engines: list[HtmlEngine] = [
        make_engine("parse5"),
        make_engine("html5lib"),
        make_engine("lxml-html"),
        make_engine("bs4-html-parser"),
    ]
    print(
        f"| Engine | Tree Construction | Full-Doc Only | Fragments | Tokenizer ({len(tok_cases)}) | Time |"
    )
    print("|---|---:|---:|---:|---:|---:|")
    full_only = [c for c in tree_cases if c.fragment is None]
    frag_only = [c for c in tree_cases if c.fragment is not None]
    for eng in engines:
        tp, tt, dt, _, _ = evaluate_trees(eng, tree_cases)
        fp, ft, _, _, _ = evaluate_trees(eng, full_only)
        if eng.supports_fragments:
            frp, frt, _, _, _ = evaluate_trees(eng, frag_only)
            frag_s = f"{frp}/{frt} ({frp/frt*100:.2f}%)"
        else:
            frag_s = "N/A"
        if eng.supports_tokens:
            tkp, tkt, dtk, _, _ = evaluate_tokens(eng, tok_cases)
            tok_s = f"{tkp}/{tkt} ({tkp/tkt*100:.2f}%)"
            dt += dtk
        else:
            tok_s = "N/A"
        tree_s = f"{tp}/{tt} ({tp/tt*100:.2f}%)"
        full_s = f"{fp}/{ft} ({fp/ft*100:.2f}%)"
        print(f"| `{eng.name}` | {tree_s} | {full_s} | {frag_s} | {tok_s} | {dt:.2f}s |")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Run html5lib-tests conformance suite.")
    parser.add_argument(
        "--engine",
        default="parse5",
        choices=["parse5", "html5lib", "lxml-html", "bs4-html-parser", "lean", "lean-batch", "broken-dummy"],
    )
    parser.add_argument("--bin", dest="binary", help="Path to Lean html-cli binary.")
    parser.add_argument("--mode", choices=["tree", "tokens", "all"], default="tree")
    parser.add_argument("--file", dest="file_filter", help="Filter .dat/.test filename substring.")
    parser.add_argument("--case", action="append", help="Filter specific case ID(s).")
    parser.add_argument("--include-scripted", action="store_true")
    parser.add_argument("--show-failures", type=int, default=12)
    parser.add_argument("--check-real-world", action="store_true")
    parser.add_argument("--benchmark-oracles", action="store_true")
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--h5-dir", type=Path, default=H5_TESTS_DIR)
    args = parser.parse_args()

    case_filters = set(args.case) if args.case else None
    tree_cases = load_tree_cases(
        args.h5_dir,
        include_scripted=args.include_scripted,
        file_filter=args.file_filter,
        case_filters=case_filters,
    )
    tok_cases, skipped_surr = load_tokenizer_cases(
        args.h5_dir, file_filter=args.file_filter
    )

    if args.benchmark_oracles:
        return run_oracle_benchmark(tree_cases, tok_cases)

    engine = make_engine(args.engine, binary=args.binary)
    all_ok = True
    report: dict[str, Any] = {"engine": engine.name}

    if args.mode in ("tree", "all"):
        tp, tt, dt, by_file, fails = evaluate_trees(engine, tree_cases)
        all_ok = all_ok and (tp == tt)
        report["tree"] = {
            "passed": tp,
            "total": tt,
            "elapsed_s": dt,
            "failures_by_file": by_file,
            "failures": [asdict(f) for f in fails[:50]],
        }
        print(f"=== html5lib-tests Tree Construction: engine={engine.name} ({dt:.2f}s) ===")
        print(f"  Exact tree match: {tp}/{tt} ({(tp/tt*100.0 if tt else 0.0):.2f}%)")
        if by_file:
            print("  Failures by .dat file:")
            for fn, cnt in list(by_file.items())[:12]:
                print(f"    {fn:<32s} {cnt:4d}")
        if fails and args.show_failures > 0:
            print(f"  Shortest failing cases ({min(args.show_failures, len(fails))}/{len(fails)}):")
            for f in fails[: args.show_failures]:
                print(f"  - [{f.kind}] {f.case_id} ({f.input_len}B) data={f.data_repr}")
                for ln in f.detail.splitlines()[:6]:
                    print(f"      {ln}")

    if args.mode in ("tokens", "all") and engine.supports_tokens:
        tkp, tkt, dtk, by_file_t, fails_t = evaluate_tokens(engine, tok_cases)
        all_ok = all_ok and (tkp == tkt)
        report["tokens"] = {
            "passed": tkp,
            "total": tkt,
            "skipped_surrogates": skipped_surr,
            "elapsed_s": dtk,
            "failures_by_file": by_file_t,
            "failures": [asdict(f) for f in fails_t[:50]],
        }
        print(f"\n=== html5lib-tests Tokenizer: engine={engine.name} ({dtk:.2f}s) ===")
        print(
            f"  Exact token match: {tkp}/{tkt} ({(tkp/tkt*100.0 if tkt else 0.0):.2f}%) "
            f"(skipped {skipped_surr} lone-surrogate tests)"
        )
        if by_file_t:
            print("  Failures by .test file:")
            for fn, cnt in list(by_file_t.items())[:10]:
                print(f"    {fn:<32s} {cnt:4d}")
        if fails_t and args.show_failures > 0:
            print(f"  Shortest failing tokenizer cases ({min(args.show_failures, len(fails_t))}/{len(fails_t)}):")
            for f in fails_t[: args.show_failures]:
                print(f"  - [{f.kind}] {f.case_id} ({f.input_len}B) data={f.data_repr}")
                for ln in f.detail.splitlines()[:4]:
                    print(f"      {ln}")

    if args.check_real_world:
        rw_ok = check_real_world_html(engine, Parse5Engine())
        all_ok = all_ok and rw_ok

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
