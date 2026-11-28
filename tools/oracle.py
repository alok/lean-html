"""Unified WHATWG HTML5 parser & oracle adapters for lean-html differential testing.

Supported engines:
  - `parse5` (primary gold-standard WHATWG HTML5 oracle — Node `parse5 8.1.1`):
      1,764/1,792 (98.44%) on non-scripted `html5lib-tests` tree construction
      (100.00% on everything except Sept 2025 relaxed `<select>`), ~0.12s full run,
      plus full WHATWG tokenizer & XSS DOM re-parse auditing.
  - `html5lib` (secondary cross-check — Python `html5lib 1.1` DOM builder).
  - `lxml-html` (C `libxml2 2.14.6` HTML parser — benchmark comparison).
  - `bs4-html-parser` (Python stdlib `html.parser` via BeautifulSoup4 — baseline control).
  - `lean` / `lean-batch`:
      Our Lean 4 `html-cli` binary aligned with `docs/SPEC.md` §7.2:
        - `html-cli tree [--script-on]` / `batch-tree <manifest.tsv>`
        - `html-cli fragment --context <ctx> [--script-on]` / `batch-fragment <manifest.tsv>`
        - `html-cli tokens [--state <s>] [--last-start-tag <t>]` / `batch-tokens <manifest.tsv>`
        - `html-cli sanitize [--fragment]` / `batch-sanitize [--fragment] <manifest.tsv>`
      Exact framing: `===CASE <id> OK|ERR <utf8_byte_len>\\n<bytes>\\n`
  - `broken-dummy`:
      Deliberately flawed parser (fooling control).
"""

from __future__ import annotations

import concurrent.futures
import json
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Protocol

import html5lib
from bs4 import BeautifulSoup, Comment, Doctype, NavigableString, Tag
from lxml import html as lxml_html

TOOLS_DIR = Path(__file__).resolve().parent
NODE_ORACLE_JS = TOOLS_DIR / "node_oracle" / "oracle.js"


@dataclass(frozen=True)
class TreeRequest:
    case_id: str
    html: str
    fragment: str | None = None
    scripting: bool = False


@dataclass(frozen=True)
class TreeResult:
    ok: bool
    tree: str = ""
    error: str = ""
    timed_out: bool = False
    crashed: bool = False


@dataclass(frozen=True)
class TokenRequest:
    case_id: str
    html: str
    state: str = "data"
    last_start_tag: str | None = None


@dataclass(frozen=True)
class TokenResult:
    ok: bool
    tokens: list[Any]
    error: str = ""
    timed_out: bool = False
    crashed: bool = False


@dataclass(frozen=True)
class SanitizeResult:
    ok: bool
    html: str = ""
    error: str = ""
    timed_out: bool = False
    crashed: bool = False


@dataclass(frozen=True)
class XssAuditResult:
    safe: bool
    violations: list[str]
    has_safe_content: bool


class HtmlEngine(Protocol):
    name: str
    supports_fragments: bool
    supports_tokens: bool
    supports_sanitize: bool

    def parse_trees_batch(
        self, reqs: list[TreeRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TreeResult]: ...

    def tokenize_batch(
        self, reqs: list[TokenRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TokenResult]: ...

    def sanitize_batch(
        self, items: list[tuple[str, str]], *, timeout_s: float = 15.0
    ) -> dict[str, SanitizeResult]: ...


def audit_xss_with_parse5(items: list[tuple[str, str]]) -> dict[str, XssAuditResult]:
    """Re-parse sanitized HTML fragments through `parse5` and assert zero XSS survives."""
    if not items:
        return {}
    payload = "\n".join(json.dumps({"id": cid, "html": h}) for cid, h in items) + "\n"
    proc = subprocess.run(
        ["node", str(NODE_ORACLE_JS), "batch-audit-xss"],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
        timeout=30.0,
    )
    out: dict[str, XssAuditResult] = {}
    for line in proc.stdout.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        out[str(row["id"])] = XssAuditResult(
            safe=bool(row["safe"]),
            violations=[str(v) for v in row.get("violations", [])],
            has_safe_content=bool(row.get("hasSafeContent", False)),
        )
    return out


def _safe_utf8_encode(s: str) -> bytes:
    """Encode strings (including lone surrogates from tokenizer tests) into UTF-8 bytes."""
    return s.encode("utf-8", errors="replace")


class Parse5Engine:
    """Primary gold-standard WHATWG HTML5 oracle (`parse5 8.1.1`)."""

    name = "parse5"
    supports_fragments = True
    supports_tokens = True
    supports_sanitize = False

    def parse_trees_batch(
        self, reqs: list[TreeRequest], *, timeout_s: float = 30.0
    ) -> dict[str, TreeResult]:
        if not reqs:
            return {}
        payload = (
            "\n".join(
                json.dumps(
                    {
                        "id": r.case_id,
                        "html": r.html,
                        "fragment": r.fragment,
                        "scripting": r.scripting,
                    },
                    ensure_ascii=True,
                )
                for r in reqs
            )
            + "\n"
        )
        try:
            proc = subprocess.run(
                ["node", str(NODE_ORACLE_JS), "batch-tree"],
                input=payload,
                text=True,
                capture_output=True,
                timeout=max(timeout_s, 10.0 + 0.01 * len(reqs)),
            )
        except subprocess.TimeoutExpired:
            return {r.case_id: TreeResult(ok=False, error="timeout", timed_out=True) for r in reqs}
        if proc.returncode != 0:
            err = proc.stderr.strip() or f"parse5 exited {proc.returncode}"
            return {r.case_id: TreeResult(ok=False, error=err) for r in reqs}

        out: dict[str, TreeResult] = {}
        for line in proc.stdout.splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            cid = str(row["id"])
            if row["ok"]:
                out[cid] = TreeResult(ok=True, tree=str(row["tree"]))
            else:
                out[cid] = TreeResult(ok=False, error=str(row.get("error") or ""))
        return out

    def tokenize_batch(
        self, reqs: list[TokenRequest], *, timeout_s: float = 30.0
    ) -> dict[str, TokenResult]:
        if not reqs:
            return {}
        payload = (
            "\n".join(
                json.dumps(
                    {
                        "id": r.case_id,
                        "html": r.html,
                        "state": r.state,
                        "lastStartTag": r.last_start_tag,
                    },
                    ensure_ascii=True,
                )
                for r in reqs
            )
            + "\n"
        )
        try:
            proc = subprocess.run(
                ["node", str(NODE_ORACLE_JS), "batch-tokens"],
                input=payload,
                text=True,
                capture_output=True,
                timeout=max(timeout_s, 15.0 + 0.005 * len(reqs)),
            )
        except subprocess.TimeoutExpired:
            return {r.case_id: TokenResult(ok=False, tokens=[], error="timeout", timed_out=True) for r in reqs}
        if proc.returncode != 0:
            err = proc.stderr.strip() or f"parse5 exited {proc.returncode}"
            return {r.case_id: TokenResult(ok=False, tokens=[], error=err) for r in reqs}

        out: dict[str, TokenResult] = {}
        for line in proc.stdout.splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            cid = str(row["id"])
            if row["ok"]:
                out[cid] = TokenResult(ok=True, tokens=list(row["tokens"]))
            else:
                out[cid] = TokenResult(ok=False, tokens=[], error=str(row.get("error") or ""))
        return out

    def sanitize_batch(
        self, items: list[tuple[str, str]], *, timeout_s: float = 15.0
    ) -> dict[str, SanitizeResult]:
        raise NotImplementedError("parse5 is a parser oracle, not a sanitizer")


def _dump_minidom_tree(doc: Any) -> str:
    lines: list[str] = []

    def fmt_tag(node: Any) -> str:
        ns = getattr(node, "namespaceURI", None)
        if ns == "http://www.w3.org/2000/svg":
            return f"svg {node.tagName}"
        if ns == "http://www.w3.org/1998/Math/MathML":
            return f"math {node.tagName}"
        return str(node.tagName)

    def fmt_attr(a: Any) -> str:
        ns = getattr(a, "namespaceURI", None)
        if ns == "http://www.w3.org/1999/xlink":
            return f"xlink {a.localName}"
        if ns == "http://www.w3.org/XML/1998/namespace":
            return f"xml {a.localName}"
        if ns == "http://www.w3.org/2000/xmlns/":
            return f"xmlns {a.localName}"
        return str(a.name)

    def walk(node: Any, depth: int) -> None:
        ind = "| " + "  " * depth
        nt = node.nodeType
        if nt in (9, 11):
            for ch in node.childNodes:
                walk(ch, depth)
        elif nt == 10:
            pub = node.publicId or ""
            sys_id = node.systemId or ""
            if pub or sys_id:
                lines.append(f'{ind}<!DOCTYPE {node.name} "{pub}" "{sys_id}">')
            else:
                lines.append(f"{ind}<!DOCTYPE {node.name}>")
        elif nt == 8:
            lines.append(f"{ind}<!-- {node.data} -->")
        elif nt == 3:
            lines.append(f'{ind}"{node.data}"')
        elif nt == 1:
            lines.append(f"{ind}<{fmt_tag(node)}>")
            attrs: list[tuple[str, str]] = []
            if node.attributes:
                for i in range(node.attributes.length):
                    a = node.attributes.item(i)
                    attrs.append((fmt_attr(a), str(a.value)))
            attrs.sort(key=lambda kv: kv[0])
            aind = "| " + "  " * (depth + 1)
            for k, v in attrs:
                lines.append(f'{aind}{k}="{v}"')
            for ch in node.childNodes:
                walk(ch, depth + 1)

    walk(doc, 0)
    return "\n".join(lines)


class Html5LibEngine:
    """Secondary Python WHATWG HTML5 engine (`html5lib 1.1`)."""

    name = "html5lib"
    supports_fragments = True
    supports_tokens = False
    supports_sanitize = False

    def parse_trees_batch(
        self, reqs: list[TreeRequest], *, timeout_s: float = 30.0
    ) -> dict[str, TreeResult]:
        out: dict[str, TreeResult] = {}
        for r in reqs:
            try:
                p = html5lib.HTMLParser(tree=html5lib.getTreeBuilder("dom"))
                if r.fragment:
                    parts = r.fragment.split()
                    container = parts[-1]
                    dom = p.parseFragment(r.html, container=container)
                else:
                    dom = p.parse(r.html)
                out[r.case_id] = TreeResult(ok=True, tree=_dump_minidom_tree(dom))
            except Exception as exc:
                out[r.case_id] = TreeResult(ok=False, error=str(exc))
        return out

    def tokenize_batch(
        self, reqs: list[TokenRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TokenResult]:
        raise NotImplementedError

    def sanitize_batch(
        self, items: list[tuple[str, str]], *, timeout_s: float = 15.0
    ) -> dict[str, SanitizeResult]:
        raise NotImplementedError


class LxmlHtmlEngine:
    """C `libxml2` HTML parser via `lxml.html` (benchmark comparison)."""

    name = "lxml-html"
    supports_fragments = False
    supports_tokens = False
    supports_sanitize = False

    def _dump_elem(self, root: Any) -> str:
        lines: list[str] = []

        def walk(node: Any, depth: int) -> None:
            ind = "| " + "  " * depth
            if isinstance(node, lxml_html.HtmlComment):
                lines.append(f"{ind}<!-- {node.text or ''} -->")
                return
            if not isinstance(node.tag, str):
                return
            lines.append(f"{ind}<{node.tag}>")
            aind = "| " + "  " * (depth + 1)
            for k in sorted(node.attrib.keys()):
                lines.append(f'{aind}{k}="{node.attrib[k]}"')
            if node.text:
                lines.append(f'{aind}"{node.text}"')
            for ch in node:
                walk(ch, depth + 1)
                if ch.tail:
                    lines.append(f'{aind}"{ch.tail}"')

        walk(root, 0)
        return "\n".join(lines)

    def parse_trees_batch(
        self, reqs: list[TreeRequest], *, timeout_s: float = 30.0
    ) -> dict[str, TreeResult]:
        out: dict[str, TreeResult] = {}
        for r in reqs:
            try:
                if not r.html.strip():
                    out[r.case_id] = TreeResult(ok=True, tree="| <html>\n|   <head>\n|   <body>")
                    continue
                doc = lxml_html.fromstring(r.html)
                out[r.case_id] = TreeResult(ok=True, tree=self._dump_elem(doc))
            except Exception as exc:
                out[r.case_id] = TreeResult(ok=False, error=str(exc))
        return out

    def tokenize_batch(
        self, reqs: list[TokenRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TokenResult]:
        raise NotImplementedError

    def sanitize_batch(
        self, items: list[tuple[str, str]], *, timeout_s: float = 15.0
    ) -> dict[str, SanitizeResult]:
        raise NotImplementedError


class Bs4HtmlParserEngine:
    """Python stdlib `html.parser` via BeautifulSoup4 (baseline control)."""

    name = "bs4-html-parser"
    supports_fragments = False
    supports_tokens = False
    supports_sanitize = False

    def parse_trees_batch(
        self, reqs: list[TreeRequest], *, timeout_s: float = 30.0
    ) -> dict[str, TreeResult]:
        out: dict[str, TreeResult] = {}
        for r in reqs:
            try:
                soup = BeautifulSoup(r.html, "html.parser")
                lines: list[str] = []

                def walk(node: Any, depth: int) -> None:
                    ind = "| " + "  " * depth
                    if isinstance(node, Doctype):
                        lines.append(f"{ind}<!DOCTYPE {str(node)}>")
                    elif isinstance(node, Comment):
                        lines.append(f"{ind}<!-- {str(node)} -->")
                    elif isinstance(node, NavigableString):
                        lines.append(f'{ind}"{str(node)}"')
                    elif isinstance(node, Tag):
                        if node.name == "[document]":
                            for ch in node.children:
                                walk(ch, depth)
                            return
                        lines.append(f"{ind}<{node.name}>")
                        aind = "| " + "  " * (depth + 1)
                        for k in sorted(node.attrs.keys()):
                            v = node.attrs[k]
                            vs = " ".join(str(x) for x in v) if isinstance(v, list) else str(v)
                            lines.append(f'{aind}{k}="{vs}"')
                        for ch in node.children:
                            walk(ch, depth + 1)

                walk(soup, 0)
                out[r.case_id] = TreeResult(ok=True, tree="\n".join(lines))
            except Exception as exc:
                out[r.case_id] = TreeResult(ok=False, error=str(exc))
        return out

    def tokenize_batch(
        self, reqs: list[TokenRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TokenResult]:
        raise NotImplementedError

    def sanitize_batch(
        self, items: list[tuple[str, str]], *, timeout_s: float = 15.0
    ) -> dict[str, SanitizeResult]:
        raise NotImplementedError


def _parse_batch_framed_stdout(data: bytes) -> dict[str, tuple[bool, bytes]]:
    """Parse exact UTF-8 byte-length framed batch output:
      ===CASE <id> OK <utf8_byte_len>\\n<bytes>\\n
      ===CASE <id> ERR <utf8_byte_len>\\n<bytes>\\n
    """
    results: dict[str, tuple[bool, bytes]] = {}
    pos = 0
    n = len(data)
    prefix = b"===CASE "
    while pos < n:
        while pos < n and data[pos : pos + 1] in (b"\n", b"\r"):
            pos += 1
        if pos >= n:
            break
        nl = data.find(b"\n", pos)
        if nl == -1:
            raise ValueError(f"Truncated batch header at byte {pos}")
        header = data[pos:nl].decode("utf-8", errors="replace").rstrip("\r")
        if not header.startswith("===CASE "):
            raise ValueError(f"Expected '===CASE ' header, got {header!r}")
        parts = header[len(prefix) :].rsplit(" ", 2)
        if len(parts) != 3:
            raise ValueError(f"Malformed batch header: {header!r}")
        cid, status, blen_str = parts
        blen = int(blen_str)
        body_start = nl + 1
        body_end = body_start + blen
        if body_end > n:
            raise ValueError(
                f"Truncated batch payload for {cid}: need {blen}, have {n - body_start}"
            )
        results[cid] = (status == "OK", data[body_start:body_end])
        pos = body_end
    return results


def _normalize_state_cli(state: str) -> str:
    s = state.strip().lower()
    if s in ("data", "data state"):
        return "data"
    if s in ("rcdata", "rcdata state"):
        return "rcdata"
    if s in ("rawtext", "rawtext state"):
        return "rawtext"
    if s in ("script-data", "scriptdata", "script data state"):
        return "script-data"
    if s in ("plaintext", "plaintext state"):
        return "plaintext"
    if s in ("cdata", "cdatasection", "cdata section state"):
        return "cdata"
    return "data"


class LeanHtmlCliEngine:
    """Adapter for our Lean 4 `html-cli` binary (`docs/SPEC.md` §7.2)."""

    supports_fragments = True
    supports_tokens = True
    supports_sanitize = True

    def __init__(
        self, binary: str | Path, *, batch: bool = False, workers: int = 8
    ) -> None:
        self.binary = str(binary)
        self.batch = batch
        self._workers = workers
        self.name = "lean-batch" if batch else "lean"

    def _run_batch(
        self,
        cmd: list[str],
        manifest_lines: list[str],
        timeout_s: float,
    ) -> tuple[dict[str, tuple[bool, bytes]] | None, str, bool, bool]:
        with tempfile.TemporaryDirectory(prefix="lean_html_batch_") as tmpdir:
            mpath = Path(tmpdir) / "manifest.tsv"
            mpath.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")
            try:
                proc = subprocess.run(
                    [*cmd, str(mpath)],
                    capture_output=True,
                    timeout=max(timeout_s, 15.0 + 0.015 * len(manifest_lines)),
                )
            except subprocess.TimeoutExpired:
                return None, "batch timeout", True, False
            if proc.returncode < 0:
                return None, f"signal {-proc.returncode}", False, True
            if proc.returncode != 0 and not proc.stdout.startswith(b"===CASE "):
                err = proc.stderr.decode("utf-8", errors="replace").strip()
                return None, f"batch failed: {err}", False, False
            try:
                return _parse_batch_framed_stdout(proc.stdout), "", False, False
            except ValueError as exc:
                return None, f"batch framing error: {exc}", False, False

    def parse_trees_batch(
        self, reqs: list[TreeRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TreeResult]:
        if self.batch and len(reqs) > 1:
            out: dict[str, TreeResult] = {}
            doc_reqs = [r for r in reqs if r.fragment is None]
            frag_reqs = [r for r in reqs if r.fragment is not None]

            with tempfile.TemporaryDirectory(prefix="lean_html_inputs_") as tmpdir:
                tmp = Path(tmpdir)
                if doc_reqs:
                    mlines: list[str] = []
                    for i, r in enumerate(doc_reqs):
                        fp = tmp / f"doc_{i:06d}.html"
                        fp.write_bytes(_safe_utf8_encode(r.html))
                        sid = r.case_id.replace("\t", "_").replace("\n", "_")
                        smode = "script-on" if r.scripting else "script-off"
                        mlines.append(f"{sid}\t{fp}\t{smode}")
                    framed, err, to, cr = self._run_batch([self.binary, "batch-tree"], mlines, timeout_s)
                    for r in doc_reqs:
                        sid = r.case_id.replace("\t", "_").replace("\n", "_")
                        if framed is None:
                            out[r.case_id] = TreeResult(ok=False, error=err, timed_out=to, crashed=cr)
                        elif sid not in framed:
                            out[r.case_id] = TreeResult(ok=False, error="missing from batch output")
                        else:
                            ok, pay = framed[sid]
                            txt = pay.decode("utf-8", errors="replace").rstrip("\n")
                            out[r.case_id] = (
                                TreeResult(ok=True, tree=txt) if ok else TreeResult(ok=False, error=txt)
                            )
                if frag_reqs:
                    mlines = []
                    for i, r in enumerate(frag_reqs):
                        fp = tmp / f"frag_{i:06d}.html"
                        fp.write_bytes(_safe_utf8_encode(r.html))
                        sid = r.case_id.replace("\t", "_").replace("\n", "_")
                        ctx = (r.fragment or "div").replace("\t", " ")
                        smode = "script-on" if r.scripting else "script-off"
                        mlines.append(f"{sid}\t{ctx}\t{fp}\t{smode}")
                    framed, err, to, cr = self._run_batch([self.binary, "batch-fragment"], mlines, timeout_s)
                    for r in frag_reqs:
                        sid = r.case_id.replace("\t", "_").replace("\n", "_")
                        if framed is None:
                            out[r.case_id] = TreeResult(ok=False, error=err, timed_out=to, crashed=cr)
                        elif sid not in framed:
                            out[r.case_id] = TreeResult(ok=False, error="missing from batch output")
                        else:
                            ok, pay = framed[sid]
                            txt = pay.decode("utf-8", errors="replace").rstrip("\n")
                            out[r.case_id] = (
                                TreeResult(ok=True, tree=txt) if ok else TreeResult(ok=False, error=txt)
                            )
            return out

        def run_one(r: TreeRequest) -> tuple[str, TreeResult]:
            if r.fragment is not None:
                args = [self.binary, "fragment", "--context", r.fragment]
            else:
                args = [self.binary, "tree"]
            if r.scripting:
                args.append("--script-on")
            try:
                proc = subprocess.run(
                    args,
                    input=_safe_utf8_encode(r.html),
                    capture_output=True,
                    timeout=timeout_s,
                )
            except subprocess.TimeoutExpired:
                return r.case_id, TreeResult(ok=False, error="timeout", timed_out=True)
            if proc.returncode < 0:
                return r.case_id, TreeResult(ok=False, error=f"signal {-proc.returncode}", crashed=True)
            if proc.returncode != 0:
                return r.case_id, TreeResult(
                    ok=False, error=proc.stderr.decode("utf-8", errors="replace").strip()
                )
            return r.case_id, TreeResult(
                ok=True, tree=proc.stdout.decode("utf-8", errors="replace").rstrip("\n")
            )

        if len(reqs) <= 1:
            return dict(run_one(r) for r in reqs)
        with concurrent.futures.ThreadPoolExecutor(max_workers=self._workers) as ex:
            return dict(ex.map(run_one, reqs))

    def tokenize_batch(
        self, reqs: list[TokenRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TokenResult]:
        if self.batch and len(reqs) > 1:
            out: dict[str, TokenResult] = {}
            with tempfile.TemporaryDirectory(prefix="lean_html_tok_") as tmpdir:
                tmp = Path(tmpdir)
                mlines: list[str] = []
                for i, r in enumerate(reqs):
                    fp = tmp / f"tok_{i:06d}.html"
                    fp.write_bytes(_safe_utf8_encode(r.html))
                    sid = r.case_id.replace("\t", "_").replace("\n", "_")
                    st = _normalize_state_cli(r.state)
                    lst = (r.last_start_tag or "").replace("\t", "")
                    mlines.append(f"{sid}\t{st}\t{lst}\t{fp}")
                framed, err, to, cr = self._run_batch([self.binary, "batch-tokens"], mlines, timeout_s)
                for r in reqs:
                    sid = r.case_id.replace("\t", "_").replace("\n", "_")
                    if framed is None:
                        out[r.case_id] = TokenResult(ok=False, tokens=[], error=err, timed_out=to, crashed=cr)
                    elif sid not in framed:
                        out[r.case_id] = TokenResult(ok=False, tokens=[], error="missing from batch output")
                    else:
                        ok, pay = framed[sid]
                        txt = pay.decode("utf-8", errors="replace").strip()
                        if not ok:
                            out[r.case_id] = TokenResult(ok=False, tokens=[], error=txt)
                        else:
                            try:
                                out[r.case_id] = TokenResult(ok=True, tokens=list(json.loads(txt)))
                            except Exception as exc:
                                out[r.case_id] = TokenResult(ok=False, tokens=[], error=f"JSON error: {exc}")
            return out

        def run_one(r: TokenRequest) -> tuple[str, TokenResult]:
            args = [self.binary, "tokens", "--state", _normalize_state_cli(r.state)]
            if r.last_start_tag:
                args.extend(["--last-start-tag", r.last_start_tag])
            try:
                proc = subprocess.run(
                    args,
                    input=_safe_utf8_encode(r.html),
                    capture_output=True,
                    timeout=timeout_s,
                )
            except subprocess.TimeoutExpired:
                return r.case_id, TokenResult(ok=False, tokens=[], error="timeout", timed_out=True)
            if proc.returncode < 0:
                return r.case_id, TokenResult(ok=False, tokens=[], error=f"signal {-proc.returncode}", crashed=True)
            if proc.returncode != 0:
                return r.case_id, TokenResult(
                    ok=False, tokens=[], error=proc.stderr.decode("utf-8", errors="replace").strip()
                )
            try:
                toks = list(json.loads(proc.stdout.decode("utf-8", errors="replace")))
                return r.case_id, TokenResult(ok=True, tokens=toks)
            except Exception as exc:
                return r.case_id, TokenResult(ok=False, tokens=[], error=f"JSON error: {exc}")

        if len(reqs) <= 1:
            return dict(run_one(r) for r in reqs)
        with concurrent.futures.ThreadPoolExecutor(max_workers=self._workers) as ex:
            return dict(ex.map(run_one, reqs))

    def sanitize_batch(
        self, items: list[tuple[str, str]], *, timeout_s: float = 15.0
    ) -> dict[str, SanitizeResult]:
        if self.batch and len(items) > 1:
            out: dict[str, SanitizeResult] = {}
            with tempfile.TemporaryDirectory(prefix="lean_html_san_") as tmpdir:
                tmp = Path(tmpdir)
                mlines: list[str] = []
                for i, (cid, h) in enumerate(items):
                    fp = tmp / f"san_{i:06d}.html"
                    fp.write_bytes(_safe_utf8_encode(h))
                    sid = cid.replace("\t", "_").replace("\n", "_")
                    mlines.append(f"{sid}\t{fp}")
                framed, err, to, cr = self._run_batch(
                    [self.binary, "batch-sanitize", "--fragment"], mlines, timeout_s
                )
                for cid, _ in items:
                    sid = cid.replace("\t", "_").replace("\n", "_")
                    if framed is None:
                        out[cid] = SanitizeResult(ok=False, error=err, timed_out=to, crashed=cr)
                    elif sid not in framed:
                        out[cid] = SanitizeResult(ok=False, error="missing from batch output")
                    else:
                        ok, pay = framed[sid]
                        txt = pay.decode("utf-8", errors="replace")
                        out[cid] = SanitizeResult(ok=True, html=txt) if ok else SanitizeResult(ok=False, error=txt)
            return out

        out_single: dict[str, SanitizeResult] = {}
        for cid, h in items:
            try:
                proc = subprocess.run(
                    [self.binary, "sanitize", "--fragment"],
                    input=_safe_utf8_encode(h),
                    capture_output=True,
                    timeout=timeout_s,
                )
            except subprocess.TimeoutExpired:
                out_single[cid] = SanitizeResult(ok=False, error="timeout", timed_out=True)
                continue
            if proc.returncode < 0:
                out_single[cid] = SanitizeResult(ok=False, error=f"signal {-proc.returncode}", crashed=True)
            elif proc.returncode != 0:
                out_single[cid] = SanitizeResult(
                    ok=False, error=proc.stderr.decode("utf-8", errors="replace").strip()
                )
            else:
                out_single[cid] = SanitizeResult(
                    ok=True, html=proc.stdout.decode("utf-8", errors="replace")
                )
        return out_single


class BrokenDummyEngine:
    """Deliberately flawed HTML parser/sanitizer (fooling control)."""

    name = "broken-dummy"
    supports_fragments = True
    supports_tokens = True
    supports_sanitize = True

    def parse_trees_batch(
        self, reqs: list[TreeRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TreeResult]:
        return {
            r.case_id: TreeResult(ok=True, tree="| <html>\n|   <head>\n|   <body>")
            for r in reqs
        }

    def tokenize_batch(
        self, reqs: list[TokenRequest], *, timeout_s: float = 15.0
    ) -> dict[str, TokenResult]:
        return {r.case_id: TokenResult(ok=True, tokens=[]) for r in reqs}

    def sanitize_batch(
        self, items: list[tuple[str, str]], *, timeout_s: float = 15.0
    ) -> dict[str, SanitizeResult]:
        # Intentionally passes XSS payloads through unsanitized!
        return {cid: SanitizeResult(ok=True, html=h) for cid, h in items}


def make_engine(
    engine_name: str, *, binary: str | None = None, workers: int = 8
) -> HtmlEngine:
    if engine_name == "parse5":
        return Parse5Engine()
    if engine_name == "html5lib":
        return Html5LibEngine()
    if engine_name == "lxml-html":
        return LxmlHtmlEngine()
    if engine_name == "bs4-html-parser":
        return Bs4HtmlParserEngine()
    if engine_name == "lean":
        if not binary:
            raise ValueError("--bin is required for --engine lean")
        return LeanHtmlCliEngine(binary, batch=False, workers=workers)
    if engine_name == "lean-batch":
        if not binary:
            raise ValueError("--bin is required for --engine lean-batch")
        return LeanHtmlCliEngine(binary, batch=True, workers=workers)
    if engine_name == "broken-dummy":
        return BrokenDummyEngine()
    raise ValueError(f"Unknown engine: {engine_name!r}")
