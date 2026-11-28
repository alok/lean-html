#!/usr/bin/env python3
"""Grammar-guided + mutation-based WHATWG HTML5 differential fuzzer, DoS suite, & OWASP XSS verifier.

Features:
  - Grammar-guided HTML5 generator covering adoption agency misnested formatting,
    foster parenting, SVG/MathML foreign content & integration points, `<template>`,
    RCDATA/RAWTEXT/script/plaintext, void elements, named/numeric/Windows-1252 entities,
    bogus comments, unquoted/quoted attributes, quirks doctypes, and fragment contexts.
  - Seed mutator over `html5lib-tests` + real-world HTML pages.
  - HTML5 DoS stress suite (`--dos`): adoption-agency bombs, 10,000 unclosed `<div>`/`<b>`
    tags, foster-parenting bombs, 500-deep tables, huge attributes, NUL/invalid UTF-8.
  - OWASP XSS Sanitizer verifier (`--xss`): runs all 19 OWASP XSS vectors through
    target `sanitize` and re-parses outputs through `parse5` to catch even mXSS!
  - Multi-stage `ddmin` counterexample minimizer saving minimal reproducers under `tools/regressions/`.

Usage:
  cd tools && uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/html-cli --count 1000 --dos --xss
  cd tools && uv run diff_fuzz.py --target parse5 --oracle parse5 --count 300 --dos --no-save
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from oracle import (
    HtmlEngine,
    TreeRequest,
    audit_xss_with_parse5,
    make_engine,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = Path(__file__).resolve().parent
H5_TESTS_DIR = REPO_ROOT / "test-data" / "html5lib-tests"
REAL_WORLD_DIR = REPO_ROOT / "test-data" / "real-world"
DEFAULT_REGRESSIONS_DIR = TOOLS_DIR / "regressions"

HTML_TAGS = ["div", "p", "span", "a", "b", "i", "u", "s", "em", "strong", "ul", "li", "h1", "section", "article"]
VOID_TAGS = ["br", "hr", "img", "input", "meta", "link", "wbr"]
FMT_TAGS = ["b", "i", "u", "s", "a", "font", "code", "em", "small"]
TABLE_TAGS = ["table", "thead", "tbody", "tr", "td", "th", "caption", "colgroup", "col"]
RAW_TAGS = ["script", "style", "textarea", "title", "xmp", "iframe", "noembed"]
ENTITIES = [
    "&amp;",
    "&lt;",
    "&gt;",
    "&quot;",
    "&apos;",
    "&nbsp;",
    "&copy;",
    "&copy",
    "&mdash;",
    "&int;",
    "&infin;",
    "&notit;",
    "&notin;",
    "&#65;",
    "&#x3BB;",
    "&#x1F680;",
    "&#0;",
    "&#128;",
    "&#159;",
    "&#xD800;",
    "&#x110000;",
]
FRAG_CONTEXTS = ["div", "p", "table", "tbody", "tr", "td", "ul", "template", "svg g", "math mtext"]


class Html5GrammarGenerator:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng

    def _gen_attrs(self) -> str:
        r = self.rng
        out: list[str] = []
        for _ in range(r.randint(0, 3)):
            k = r.choice(["id", "class", "href", "title", "data-x", "disabled", "viewBox", "xlink:href"])
            style = r.randrange(4)
            if style == 0:
                out.append(k)
            elif style == 1:
                v = r.choice(["foo", "a=b", "1/2", "x&amp;y", "x&copy=1"])
                out.append(f"{k}={v}")
            elif style == 2:
                v = r.choice(["a b", 'x "y"', "a&amp;b", "&#128;", "a\nb"])
                out.append(f"{k}='{v}'")
            else:
                v = r.choice(["hello", "x&lt;y", "&#x1F680;", "a'b", ""])
                out.append(f'{k}="{v}"')
        return (" " + " ".join(out)) if out else ""

    def gen_adoption_agency(self) -> str:
        r = self.rng
        tags = [r.choice(FMT_TAGS) for _ in range(r.randint(2, 5))]
        pieces: list[str] = ["<p>"]
        for t in tags:
            pieces.append(f"<{t}{self._gen_attrs()}>")
            pieces.append(r.choice(["x", "1", "<div>block</div>", ""]))
        # Close in scrambled order to trigger AAA
        close_order = list(tags)
        r.shuffle(close_order)
        for t in close_order:
            pieces.append(r.choice(["y", " ", "<p>mid</p>", ""]))
            pieces.append(f"</{t}>")
        return "".join(pieces)

    def gen_foster_parenting(self) -> str:
        r = self.rng
        inner = "".join(
            r.choice(
                [
                    "fostered text",
                    "<div>fostered div</div>",
                    "<b>bold</b>",
                    "<tr><td>cell</td></tr>",
                    "<caption>cap</caption>",
                    "<!-- comment -->",
                    "<script>var x=1;</script>",
                    "<tr>foster in tr<td>ok</td></tr>",
                    "<template><tr><td>tpl</td></tr></template>",
                ]
            )
            for _ in range(r.randint(2, 5))
        )
        return f"<table>{inner}</table>"

    def gen_foreign_content(self) -> str:
        r = self.rng
        variant = r.randrange(3)
        if variant == 0:
            return (
                "<svg viewBox='0 0 10 10'>"
                "<linearGradient><stop/></linearGradient>"
                f"<foreignObject>{r.choice(['<p>hi</p>', '<b>bold</b>', '<div>x</div>'])}</foreignObject>"
                "<desc><p>in desc</p></desc>"
                "<g xlink:href='#a'/>"
                "</svg>"
            )
        if variant == 1:
            return (
                "<math>"
                "<mrow><mi>x</mi><mo>+</mo><mn>1</mn></mrow>"
                "<mtext><p>html in mtext</p></mtext>"
                "<annotation-xml encoding='text/html'><div>ok</div></annotation-xml>"
                "</math>"
            )
        # Breakout tags inside foreign content
        breakout = r.choice(["<p>", "<div>", "<table>", "<br>", "<h1>", "<hr>"])
        return f"<svg><g>{breakout}after</g></svg>"

    def gen_rawtext_script(self) -> str:
        r = self.rng
        tag = r.choice(RAW_TAGS)
        body = r.choice(
            [
                "a < b && c > d &amp;",
                f"<!-- <{tag}> --> </{tag}x> ok",
                "<!-- <script> var a = '</script>'; -->",
                "<p>not parsed as tag</p>",
                "line1\r\nline2",
            ]
        )
        return f"<{tag}>{body}</{tag}>after"

    def gen_comments_doctypes(self) -> str:
        r = self.rng
        dt = r.choice(
            [
                "<!DOCTYPE html>",
                "<!doctype HTML PUBLIC '-//W3C//DTD HTML 4.01//EN' 'http://www.w3.org/TR/html4/strict.dtd'>",
                "<!DOCTYPE>",
                "<!DOCTYPE html SYSTEM 'about:legacy-compat'>",
                "",
            ]
        )
        pieces = [
            dt,
            r.choice(["<!-- normal -->", "<!-->", "<!--->", "<!-- a --!>", "<?bogus pi?>", "<!bogus>", "</>"]),
            f"<div>{r.choice(ENTITIES)} {r.choice(['hello', '<br>', '<p>a<p>b'])}</div>",
        ]
        return "".join(pieces)

    def gen_template_and_misc(self) -> str:
        r = self.rng
        inner = r.choice(
            [
                "<tr><td>in template</td></tr>",
                "<col><colgroup>",
                "<template><p>nested</p></template>",
                "<option>a<option>b",
            ]
        )
        return f"<div><template>{inner}</template><p>after</p></div>"

    def gen_tree(self, depth: int = 0) -> str:
        r = self.rng
        if depth >= 3:
            return r.choice(["text", *ENTITIES, "<br>", "<img src=x>"])
        parts: list[str] = []
        for _ in range(r.randint(1, 4)):
            k = r.randrange(5)
            if k == 0:
                t = r.choice(HTML_TAGS)
                close = f"</{t}>" if r.random() < 0.75 else ""
                parts.append(f"<{t}{self._gen_attrs()}>{self.gen_tree(depth + 1)}{close}")
            elif k == 1:
                vt = r.choice(VOID_TAGS)
                slash = "/" if r.random() < 0.3 else ""
                parts.append(f"<{vt}{self._gen_attrs()}{slash}>")
            elif k == 2:
                parts.append(r.choice(ENTITIES))
            elif k == 3:
                parts.append(r.choice(["hello ", "\r\n", "\x00", "λ 🚀", "<!-- c -->"]))
            else:
                parts.append(f"</{r.choice(HTML_TAGS)}>")  # stray end tag
        return "".join(parts)

    def generate(self) -> tuple[str, str | None]:
        r = self.rng
        choice = r.randrange(8)
        if choice == 0:
            html = self.gen_adoption_agency()
        elif choice == 1:
            html = self.gen_foster_parenting()
        elif choice == 2:
            html = self.gen_foreign_content()
        elif choice == 3:
            html = self.gen_rawtext_script()
        elif choice == 4:
            html = self.gen_comments_doctypes()
        elif choice == 5:
            html = self.gen_template_and_misc()
        elif choice == 6:
            html = "<!DOCTYPE html>" + self.gen_tree(0)
        else:
            html = self.gen_tree(0)
        frag = r.choice(FRAG_CONTEXTS) if r.random() < 0.2 else None
        return html, frag


def load_mutation_seeds() -> list[tuple[str, str | None]]:
    seeds: list[tuple[str, str | None]] = []
    tree_dir = H5_TESTS_DIR / "tree-construction"
    if tree_dir.is_dir():
        for fn in ("adoption01.dat", "tables01.dat", "svg.dat", "math.dat", "template.dat", "tests1.dat"):
            p = tree_dir / fn
            if not p.is_file():
                continue
            raw = p.read_bytes().decode("utf-8", errors="replace")
            blocks = raw.split("#data\n")[1:]
            for blk in blocks[:30]:
                data_part = blk.split("\n#errors", 1)[0]
                if len(data_part) <= 512:
                    seeds.append((data_part, None))
    docs_dir = REAL_WORLD_DIR / "documents"
    if docs_dir.is_dir():
        for p in sorted(docs_dir.glob("*.html")):
            txt = p.read_text(encoding="utf-8", errors="replace")
            if len(txt) <= 4096:
                seeds.append((txt, None))
    return seeds


def mutate_html(rng: random.Random, html: str) -> str:
    s = html
    if not s:
        return "<p>a"
    for _ in range(rng.randint(1, 3)):
        op = rng.randrange(6)
        if op == 0 and len(s) > 1:
            i = rng.randrange(len(s))
            j = min(len(s), i + rng.randint(1, min(8, len(s) - i)))
            s = s[:i] + s[j:]
        elif op == 1:
            tok = rng.choice(
                [
                    "<b>", "</b>", "<p>", "</p>", "<table>", "</table>", "<tr>", "<td>",
                    "<svg>", "</svg>", "<math>", "<template>", "</template>",
                    "<script>", "</script>", "<!--", "-->", "<![CDATA[", "]]>",
                    "&amp;", "&#0;", "\x00", "<", ">", "/", '"', "'", "\r\n",
                ]
            )
            pos = rng.randrange(len(s) + 1)
            s = s[:pos] + tok + s[pos:]
        elif op == 2 and len(s) > 2:
            s = s[: rng.randint(1, len(s) - 1)]
        elif op == 3:
            i = rng.randrange(len(s))
            j = min(len(s), i + rng.randint(1, 16))
            s = s[:i] + s[i:j] + s[i:]
        elif op == 4:
            s = s.replace("<", "</", 1) if "<" in s else "<div>" + s
        else:
            s = rng.choice(["<!DOCTYPE html>", "<!DOCTYPE>", "<!-- c -->"]) + s
    return s


# ---------------------------------------------------------------------------
# Discrepancy detection & Delta Minimization (ddmin)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Discrepancy:
    kind: str  # tree_mismatch, error_mismatch, crash, timeout
    detail: str


def check_batch_discrepancies(
    reqs: list[TreeRequest],
    oracle: HtmlEngine,
    target: HtmlEngine,
    *,
    timeout_s: float,
) -> dict[str, Discrepancy]:
    ores = oracle.parse_trees_batch(reqs, timeout_s=timeout_s)
    tres = target.parse_trees_batch(reqs, timeout_s=timeout_s)
    out: dict[str, Discrepancy] = {}
    for r in reqs:
        o, t = ores[r.case_id], tres[r.case_id]
        if t.crashed:
            out[r.case_id] = Discrepancy("crash", t.error)
        elif t.timed_out:
            out[r.case_id] = Discrepancy("timeout", "timeout")
        elif o.ok != t.ok:
            out[r.case_id] = Discrepancy(
                "error_mismatch",
                f"oracle ok={o.ok} ({o.error[:100]}) vs target ok={t.ok} ({t.error[:100]})",
            )
        elif o.ok and o.tree != t.tree:
            out[r.case_id] = Discrepancy(
                "tree_mismatch",
                f"oracle={o.tree[:140]!r} vs target={t.tree[:140]!r}",
            )
    return out


def _ddmin_seq(
    seq: list[str], predicate: Callable[[list[str]], bool], *, max_evals: int = 120
) -> list[str]:
    if len(seq) <= 1:
        return seq
    n = 2
    evals = 0
    cur = list(seq)
    while len(cur) >= 2 and evals < max_evals:
        sz = max(1, len(cur) // n)
        reduced = False
        for start in range(0, len(cur), sz):
            if evals >= max_evals:
                break
            sub = cur[start : start + sz]
            if len(sub) < len(cur):
                evals += 1
                if predicate(sub):
                    cur = sub
                    n = 2
                    reduced = True
                    break
        if reduced:
            continue
        for start in range(0, len(cur), sz):
            if evals >= max_evals:
                break
            comp = cur[:start] + cur[start + sz :]
            if comp:
                evals += 1
                if predicate(comp):
                    cur = comp
                    n = max(n - 1, 2)
                    reduced = True
                    break
        if not reduced:
            if n >= len(cur):
                break
            n = min(len(cur), n * 2)
    return cur


def delta_minimize(
    html: str,
    fragment: str | None,
    initial_kind: str,
    oracle: HtmlEngine,
    target: HtmlEngine,
    *,
    timeout_s: float = 5.0,
) -> tuple[str, Discrepancy]:
    cache: dict[str, Discrepancy | None] = {}

    def test_cand(cand: str) -> Discrepancy | None:
        if cand in cache:
            return cache[cand]
        res = check_batch_discrepancies(
            [TreeRequest("min", cand, fragment=fragment, scripting=False)],
            oracle,
            target,
            timeout_s=timeout_s,
        )
        d = res.get("min")
        cache[cand] = d
        return d

    def matches(cand: str) -> bool:
        d = test_cand(cand)
        return d is not None and d.kind == initial_kind

    cur = html
    # Quick tiny probes
    for tiny in ("a", "<p>", "<b>a", "<!-->", "<svg>"):
        if len(tiny) < len(cur) and matches(tiny):
            cur = tiny
            break

    # Stage 1: HTML token-chunk ddmin (split on tag boundaries)
    tokens = [t for t in re.split(r"(<[^>]*>)", cur) if t]
    if len(tokens) > 1:
        tokens = _ddmin_seq(tokens, lambda ch: matches("".join(ch)), max_evals=80)
        cur = "".join(tokens)

    # Stage 2: char-level ddmin
    if 1 < len(cur) <= 256:
        chars = list(cur)
        chars = _ddmin_seq(chars, lambda ch: matches("".join(ch)), max_evals=100)
        cur = "".join(chars)

    final_disc = test_cand(cur)
    assert final_disc is not None
    return cur, final_disc


# ---------------------------------------------------------------------------
# HTML5 DoS Stress Suite & OWASP XSS Sanitizer Suite
# ---------------------------------------------------------------------------


def build_dos_cases() -> list[tuple[str, str, str]]:
    aaa_bomb = ("<b><i><u>" * 150) + "x" + ("</b></i></u>" * 150)
    unclosed_divs = "<div>" * 10_000 + "x"
    unclosed_b = "<b>" * 10_000 + "x"
    foster_bomb = "<table>" + ("x<div>y</div>" * 2_500) + "</table>"
    deep_table = ("<table><tr><td>" * 500) + "x" + ("</td></tr></table>" * 500)
    huge_attr = '<div data-x="' + ("a" * 262_144) + '">ok</div>'
    nul_storm = "<div>" + ("\x00a\x00" * 2_000) + "</div>"
    many_attrs = "<div " + " ".join(f"a{i}={i}" for i in range(5_000)) + ">ok</div>"

    return [
        ("dos/adoption-agency-bomb", aaa_bomb, "150x nested misnested <b><i><u> AAA bomb"),
        ("dos/unclosed-divs-10000", unclosed_divs, "10,000 unclosed <div> tags"),
        ("dos/unclosed-b-10000", unclosed_b, "10,000 unclosed <b> active formatting elements"),
        ("dos/foster-parenting-bomb", foster_bomb, "2,500 foster-parented nodes inside <table>"),
        ("dos/deep-table-500", deep_table, "500-deep nested <table><tr><td>"),
        ("dos/huge-attr-256k", huge_attr, "256 KB attribute value"),
        ("dos/nul-storm-4000", nul_storm, "4,000 embedded NUL bytes"),
        ("dos/many-attrs-5000", many_attrs, "5,000 attributes on a single element"),
    ]


def run_dos_suite(target: HtmlEngine, *, timeout_s: float = 3.0) -> bool:
    cases = build_dos_cases()
    print(f"\n=== HTML5 DoS & Resilience Stress Suite: target={target.name} (timeout={timeout_s:.1f}s/case) ===")
    all_safe = True
    for cid, payload, desc in cases:
        t0 = time.perf_counter()
        res = target.parse_trees_batch(
            [TreeRequest(cid, payload, fragment=None, scripting=False)],
            timeout_s=timeout_s,
        )[cid]
        dt = time.perf_counter() - t0
        safe = (not res.crashed) and (not res.timed_out)
        if not safe:
            all_safe = False
        tag = "SAFE" if safe else "FAIL"
        outcome = (
            "TIMEOUT"
            if res.timed_out
            else f"CRASH ({res.error})"
            if res.crashed
            else "parsed"
            if res.ok
            else f"rejected cleanly ({res.error.splitlines()[0][:60] if res.error else 'limit'})"
        )
        print(f"  [{tag}] {cid:<28s} {dt*1000:6.1f}ms  {desc} -> {outcome}")
    return all_safe


def run_xss_suite(target: HtmlEngine, *, timeout_s: float = 10.0) -> bool:
    xss_path = REAL_WORLD_DIR / "xss-vectors.json"
    if not xss_path.is_file():
        print(f"[warn] XSS vectors file not found at {xss_path}; run `uv run fetch_corpus.py`.")
        return False
    if not target.supports_sanitize:
        print(f"[skip] Engine {target.name} does not support `sanitize` mode.")
        return True

    vectors: list[dict[str, str]] = json.loads(xss_path.read_text(encoding="utf-8"))
    items = [(v["id"], v["html"]) for v in vectors]
    t0 = time.perf_counter()
    san_res = target.sanitize_batch(items, timeout_s=timeout_s)

    audit_items: list[tuple[str, str]] = []
    for cid, _ in items:
        r = san_res[cid]
        if r.ok:
            audit_items.append((cid, r.html))
    audits = audit_xss_with_parse5(audit_items)
    dt = time.perf_counter() - t0

    passed = 0
    failures: list[str] = []
    for cid, _ in items:
        r = san_res[cid]
        if not r.ok:
            failures.append(f"  - {cid}: sanitize failed ({r.error[:100]})")
            continue
        aud = audits[cid]
        if not aud.safe:
            failures.append(f"  - {cid}: XSS SURVIVED ({', '.join(aud.violations)}) -> {r.html!r:.120}")
        elif cid == "xss/safe-markdown-html" and not aud.has_safe_content:
            failures.append(f"  - {cid}: FOOLING CONTROL FAILED — safe HTML stripped to empty ({r.html!r})")
        else:
            passed += 1

    print(f"\n=== OWASP XSS Sanitizer Audit (re-parsed via parse5): target={target.name} ({dt:.2f}s) ===")
    print(f"  Vectors neutralized & verified: {passed}/{len(items)}")
    for f in failures:
        print(f)
    return passed == len(items)


def save_regression(
    reg_dir: Path,
    html: str,
    fragment: str | None,
    disc: Discrepancy,
    *,
    orig_len: int,
    seed: int,
    oracle_name: str,
    target_name: str,
) -> Path:
    reg_dir.mkdir(parents=True, exist_ok=True)
    raw = html.encode("utf-8", errors="replace")
    digest = hashlib.sha1(raw + (fragment or "").encode("utf-8")).hexdigest()[:10]
    data_path = reg_dir / f"{disc.kind}-{digest}.html"
    meta_path = reg_dir / f"{disc.kind}-{digest}.meta.json"
    data_path.write_bytes(raw)
    meta = {
        "kind": disc.kind,
        "detail": disc.detail,
        "fragment": fragment,
        "minimized_bytes": len(raw),
        "original_bytes": orig_len,
        "seed": seed,
        "oracle": oracle_name,
        "target": target_name,
        "input_repr": repr(html),
    }
    meta_path.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return data_path


def replay_regressions(
    reg_dir: Path, oracle: HtmlEngine, target: HtmlEngine, *, timeout_s: float
) -> int:
    if not reg_dir.is_dir():
        print(f"No regressions directory at {reg_dir} (0 cases).")
        return 0
    files = sorted(p for p in reg_dir.iterdir() if p.suffix == ".html")
    if not files:
        print(f"No saved HTML regressions in {reg_dir} (0 cases).")
        return 0
    reqs: list[TreeRequest] = []
    for p in files:
        meta_p = p.with_suffix(".meta.json")
        frag: str | None = None
        if meta_p.is_file():
            frag = json.loads(meta_p.read_text(encoding="utf-8")).get("fragment")
        reqs.append(
            TreeRequest(
                p.name, p.read_text(encoding="utf-8", errors="replace"), fragment=frag, scripting=False
            )
        )
    discs = check_batch_discrepancies(reqs, oracle, target, timeout_s=timeout_s)
    passed = len(files) - len(discs)
    print(f"=== Regression Replay ({reg_dir}): {passed}/{len(files)} passed ===")
    for name, d in sorted(discs.items()):
        print(f"  - [{d.kind}] {name}: {d.detail[:180]}")
    return 0 if not discs else 1


def main() -> int:
    parser = argparse.ArgumentParser(
        description="WHATWG HTML5 differential fuzzer, DoS stress suite, and OWASP XSS verifier."
    )
    parser.add_argument(
        "--target",
        required=True,
        choices=["parse5", "html5lib", "lxml-html", "bs4-html-parser", "lean", "lean-batch", "broken-dummy"],
    )
    parser.add_argument("--oracle", default="parse5", choices=["parse5", "html5lib"])
    parser.add_argument("--bin", dest="binary", help="Path to Lean html-cli binary.")
    parser.add_argument("--count", type=int, default=500)
    parser.add_argument("--batch-size", type=int, default=100)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--max-failures", type=int, default=10)
    parser.add_argument("--timeout", type=float, default=5.0)
    parser.add_argument("--dos", action="store_true")
    parser.add_argument("--dos-timeout", type=float, default=3.0)
    parser.add_argument("--xss", action="store_true")
    parser.add_argument("--no-minimize", action="store_true")
    parser.add_argument("--no-save", action="store_true")
    parser.add_argument("--regressions-dir", type=Path, default=DEFAULT_REGRESSIONS_DIR)
    parser.add_argument("--replay-regressions", action="store_true")
    args = parser.parse_args()

    oracle = make_engine(args.oracle)
    target = make_engine(args.target, binary=args.binary)

    if args.replay_regressions:
        return replay_regressions(args.regressions_dir, oracle, target, timeout_s=args.timeout)

    rng = random.Random(args.seed)
    gen = Html5GrammarGenerator(rng)
    seeds = load_mutation_seeds()

    t0 = time.perf_counter()
    total_tested = 0
    total_discrepancies = 0
    saved_hashes: set[str] = set()
    kind_counts: dict[str, int] = {}

    while total_tested < args.count and len(saved_hashes) < args.max_failures:
        batch_n = min(args.batch_size, args.count - total_tested)
        batch: list[TreeRequest] = []
        for _ in range(batch_n):
            cid = f"hfuzz_{total_tested:06d}"
            total_tested += 1
            if seeds and rng.random() < 0.35:
                seed_h, seed_f = rng.choice(seeds)
                html = mutate_html(rng, seed_h)
                frag = seed_f if target.supports_fragments else None
            else:
                html, frag = gen.generate()
                if not target.supports_fragments:
                    frag = None
            batch.append(TreeRequest(cid, html, fragment=frag, scripting=False))

        discs = check_batch_discrepancies(batch, oracle, target, timeout_s=args.timeout)
        if not discs:
            continue

        batch_map = {r.case_id: r for r in batch}
        for cid, disc in discs.items():
            total_discrepancies += 1
            kind_counts[disc.kind] = kind_counts.get(disc.kind, 0) + 1
            if len(saved_hashes) >= args.max_failures:
                continue
            req = batch_map[cid]
            if args.no_minimize:
                min_html, min_disc = req.html, disc
            else:
                min_html, min_disc = delta_minimize(
                    req.html, req.fragment, disc.kind, oracle, target, timeout_s=args.timeout
                )
            h = hashlib.sha1(min_html.encode("utf-8", errors="replace")).hexdigest()[:10]
            if h in saved_hashes:
                continue
            saved_hashes.add(h)
            if not args.no_save:
                path = save_regression(
                    args.regressions_dir,
                    min_html,
                    req.fragment,
                    min_disc,
                    orig_len=len(req.html),
                    seed=args.seed,
                    oracle_name=oracle.name,
                    target_name=target.name,
                )
                loc = str(path.relative_to(REPO_ROOT))
            else:
                loc = "(not saved)"
            print(
                f"  [FOUND {min_disc.kind}] {cid}: shrunk {len(req.html)}B -> {len(min_html)}B "
                f"frag={req.fragment} input={min_html!r} -> {loc}"
            )

    elapsed = time.perf_counter() - t0
    rate = total_tested / elapsed if elapsed > 0 else 0.0
    print(
        f"=== HTML5 Differential Fuzz Report: target={target.name} vs oracle={oracle.name} (seed={args.seed}) ==="
    )
    print(
        f"  Tested: {total_tested} inputs in {elapsed:.2f}s ({rate:.1f} inputs/s) | "
        f"Discrepancies: {total_discrepancies} | Unique minimized: {len(saved_hashes)}"
    )
    if kind_counts:
        print(f"  Breakdown: {kind_counts}")

    dos_ok = run_dos_suite(target, timeout_s=args.dos_timeout) if args.dos else True
    xss_ok = run_xss_suite(target, timeout_s=args.timeout) if args.xss else True

    return 0 if (total_discrepancies == 0 and dos_ok and xss_ok) else 1


if __name__ == "__main__":
    raise SystemExit(main())
