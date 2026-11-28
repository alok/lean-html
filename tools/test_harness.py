"""Unit & end-to-end protocol tests for the lean-html differential testing harness."""

from __future__ import annotations

import json
import stat
import sys
from pathlib import Path

from diff_fuzz import delta_minimize, run_dos_suite, run_xss_suite
from oracle import (
    BrokenDummyEngine,
    LeanHtmlCliEngine,
    Parse5Engine,
    TokenRequest,
    TreeRequest,
    _parse_batch_framed_stdout,
    audit_xss_with_parse5,
)


def test_parse5_tree_fragment_and_tokenizer() -> None:
    p5 = Parse5Engine()
    tr = p5.parse_trees_batch(
        [
            TreeRequest("doc", "<!DOCTYPE html><p><b><i>x</b></i>"),
            TreeRequest("frag", "<tr><td>cell</td></tr>", fragment="tbody"),
            TreeRequest("svg", "<svg viewBox='0 0 1 1'><g xlink:href='#a'/></svg>"),
        ]
    )
    assert tr["doc"].ok and "<b>" in tr["doc"].tree and "<i>" in tr["doc"].tree
    assert tr["frag"].ok and "| <tr>\n|   <td>\n|     \"cell\"" == tr["frag"].tree
    assert tr["svg"].ok and "<svg svg>" in tr["svg"].tree

    tk = p5.tokenize_batch([TokenRequest("t1", "<a href='1'>hi &amp; bye</a>")])
    assert tk["t1"].ok
    assert tk["t1"].tokens == [
        ["StartTag", "a", {"href": "1"}],
        ["Character", "hi & bye"],
        ["EndTag", "a"],
    ]


def test_xss_audit_catches_attacks_and_allows_safe_html() -> None:
    res = audit_xss_with_parse5(
        [
            ("bad_script", "<p>hi</p><script>alert(1)</script>"),
            ("bad_js_url", '<a href="  JaVaScRiPt:alert(1)">x</a>'),
            ("bad_onerror", '<img src="x" onerror="alert(1)">'),
            ("safe", '<p>Safe <b>bold</b> <a href="https://alok.blog/">Alok</a></p>'),
        ]
    )
    assert not res["bad_script"].safe
    assert not res["bad_js_url"].safe
    assert not res["bad_onerror"].safe
    assert res["safe"].safe and res["safe"].has_safe_content
    # BrokenDummyEngine must FAIL XSS audit (fooling control)
    assert run_xss_suite(BrokenDummyEngine()) is False


def test_dos_suite_safe_on_parse5() -> None:
    assert run_dos_suite(Parse5Engine(), timeout_s=3.0) is True


def test_batch_protocol_and_mock_html_cli(tmp_path: Path) -> None:
    p_ok = '| <html>\n|   <head>\n|   <body>\n|     "λ🚀"'.encode("utf-8")
    p_err = "limit exceeded".encode("utf-8")
    stream = (
        f"===CASE c1 OK {len(p_ok)}\n".encode("utf-8")
        + p_ok
        + b"\n"
        + f"===CASE c2 ERR {len(p_err)}\n".encode("utf-8")
        + p_err
        + b"\n"
    )
    assert _parse_batch_framed_stdout(stream) == {"c1": (True, p_ok), "c2": (False, p_err)}

    mock_cli = tmp_path / "mock-html-cli"
    mock_cli.write_text(
        f"""#!{sys.executable}
import json, pathlib, sys
cmd = sys.argv[1]
args = sys.argv[2:]
def emit(cid, ok, data):
    tag = "OK" if ok else "ERR"
    sys.stdout.buffer.write(f"===CASE {{cid}} {{tag}} {{len(data)}}\\n".encode() + data + b"\\n")

if cmd == "tree":
    sys.stdout.write('| <html>\\n|   <head>\\n|   <body>\\n|     "ok"\\n')
elif cmd == "fragment":
    sys.stdout.write('| <p>\\n|   "ok"\\n')
elif cmd == "tokens":
    sys.stdout.write(json.dumps([["Character", "ok"]]) + "\\n")
elif cmd == "sanitize":
    sys.stdout.write("<p>clean</p>")
elif cmd == "batch-tree":
    for ln in pathlib.Path(args[-1]).read_text().splitlines():
        if not ln.strip(): continue
        parts = ln.split("\\t")
        emit(parts[0], True, b'| <html>\\n|   <head>\\n|   <body>\\n|     "ok"\\n')
elif cmd == "batch-fragment":
    for ln in pathlib.Path(args[-1]).read_text().splitlines():
        if not ln.strip(): continue
        parts = ln.split("\\t")
        emit(parts[0], True, b'| <p>\\n|   "ok"\\n')
elif cmd == "batch-tokens":
    for ln in pathlib.Path(args[-1]).read_text().splitlines():
        if not ln.strip(): continue
        parts = ln.split("\\t")
        emit(parts[0], True, json.dumps([["Character", "ok"]]).encode())
elif cmd == "batch-sanitize":
    for ln in pathlib.Path(args[-1]).read_text().splitlines():
        if not ln.strip(): continue
        parts = ln.split("\\t")
        emit(parts[0], True, b"<p>clean</p>")
""",
        encoding="utf-8",
    )
    mock_cli.chmod(mock_cli.stat().st_mode | stat.S_IEXEC)

    for batch_mode in (False, True):
        eng = LeanHtmlCliEngine(mock_cli, batch=batch_mode)
        tr = eng.parse_trees_batch(
            [
                TreeRequest("d1", "ok"),
                TreeRequest("f1", "<p>ok</p>", fragment="div"),
            ]
        )
        assert tr["d1"].ok and '"ok"' in tr["d1"].tree
        assert tr["f1"].ok and "| <p>" in tr["f1"].tree

        tk = eng.tokenize_batch([TokenRequest("t1", "ok"), TokenRequest("t2", "ok", state="rcdata")])
        assert tk["t1"].ok and tk["t1"].tokens == [["Character", "ok"]]
        assert tk["t2"].ok and tk["t2"].tokens == [["Character", "ok"]]

        san = eng.sanitize_batch([("s1", "<script>x</script>"), ("s2", "<b>ok</b>")])
        assert san["s1"].ok and san["s1"].html == "<p>clean</p>"
        assert san["s2"].ok and san["s2"].html == "<p>clean</p>"


def test_delta_minimizer_shrinks_html() -> None:
    oracle = Parse5Engine()
    target = BrokenDummyEngine()
    big = "<div><p>hello world</p><b><i>misnested</b></i><span>12345</span></div>"
    shrunk, disc = delta_minimize(big, None, "tree_mismatch", oracle, target)
    assert disc.kind == "tree_mismatch"
    assert len(shrunk) <= 4
    assert len(shrunk) < len(big)
