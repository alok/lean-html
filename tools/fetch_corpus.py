#!/usr/bin/env python3
"""Reproducible WHATWG HTML5 test corpus fetcher for lean-html.

Fetches:
  1. Official `html5lib/html5lib-tests` conformance suite (tree-construction `.dat`
     + tokenizer `.test` JSON + serializer tests) into `test-data/html5lib-tests/`.
  2. Real-world HTML pages from `alok/alok.github.io` into `test-data/real-world/alok-html/`.
  3. Curated realistic blog HTML articles (MathML, SVG, `<pre><code>`, footnotes,
     tables, `<template>`, tricky entity & foreign-content pages) + OWASP XSS
     sanitizer test vectors into `test-data/real-world/documents/` and `xss-vectors.json`.

Usage:
  cd tools && uv run fetch_corpus.py [--force]
"""

from __future__ import annotations

import argparse
import base64
import json
import shutil
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
TEST_DATA_DIR = REPO_ROOT / "test-data"
HTML5LIB_TESTS_DIR = TEST_DATA_DIR / "html5lib-tests"
REAL_WORLD_DIR = TEST_DATA_DIR / "real-world"
ALOK_HTML_DIR = REAL_WORLD_DIR / "alok-html"
DOCS_DIR = REAL_WORLD_DIR / "documents"

HTML5LIB_REPO = "https://github.com/html5lib/html5lib-tests.git"
# Final commit containing the full tree-construction/*.dat suite alongside tokenizer/serializer
# (immediately before commit 224991ec10 moved tree-construction solely to WPT browser .html harnesses).
HTML5LIB_COMMIT = "9329e64694e7835d0dcff9811e22856ef6ad16f9"

ALOK_HTML_PATHS = [
    "_posts/2026-11-04-soft-superhuman.html",
    "discontinuous-derivative.html",
    "lean-pages/perfectable-lean/index.html",
    "talks/lean-unfair-advantage/index.html",
    "talks/lean-unfair-advantage/slides/index.html",
    "talks/lean-unfair-advantage/tutorial/index.html",
]

CURATED_HTML_DOCS: dict[str, str] = {
    "blog-article-mathml-svg.html": """\
<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <title>Zero-Dependency HTML5 &amp; MathML in Lean 4</title>
  <link rel="stylesheet" href="/css/main.css">
</head>
<body>
  <article data-slug="lean-html5">
    <h1 id="top">Zero-Dependency HTML5 &mdash; Parsing &amp; Rewriting</h1>
    <p>Consider the Gaussian integral:
      <math display="inline">
        <mrow>
          <msubsup><mo>&int;</mo><mrow><mo>-</mo><mi>&infin;</mi></mrow><mi>&infin;</mi></msubsup>
          <msup><mi>e</mi><mrow><mo>-</mo><msup><mi>x</mi><mn>2</mn></msup></mrow></msup>
          <mspace width="0.167em"/>
          <mi>d</mi><mi>x</mi><mo>=</mo><msqrt><mi>&pi;</mi></msqrt>
        </mrow>
      </math>
      and an inline diagram:
      <svg viewBox="0 0 120 40" width="120" height="40">
        <defs><linearGradient id="g"><stop offset="0%" stop-color="#2563eb"/></linearGradient></defs>
        <rect x="2" y="2" width="116" height="36" rx="4" fill="url(#g)"/>
        <text x="60" y="24" text-anchor="middle">HTML5</text>
      </svg>
    </p>
    <pre><code class="language-lean">def parse (s : String) : Document :=
  -- handles &lt;div&gt; &amp; &quot;quotes&quot; cleanly
  Html.parse s</code></pre>
    <table>
      <thead><tr><th>Suite</th><th>Cases</th></tr></thead>
      <tbody>
        <tr><td>tree-construction</td><td>1600+</td></tr>
        <tr><td>tokenizer</td><td>6800+</td></tr>
      </tbody>
    </table>
    <section class="footnotes">
      <ol>
        <li id="fn1"><p>See <a href="https://html.spec.whatwg.org/">WHATWG HTML</a> <a href="#fnref1">&#8617;</a></p></li>
      </ol>
    </section>
  </article>
</body>
</html>
""",
    "whatwg-adoption-foster-edge.html": """\
<!DOCTYPE html>
<!-- Adoption agency + foster parenting + void elements + rawtext + script -->
<title>Edge &amp; Quirks</title>
<style>div > p &amp; span { color: red; }</style>
<script>if (a < b && c > d) { const s = "</scr" + "ipt>"; }</script>
<p><b><i>misnested</b> formatting</i>
<table><tr><td>cell</td></tr>fostered text<div>fostered div</div></table>
<textarea><p>not a tag &amp; decoded</p></textarea>
<template><tr><td>inside template</td></tr></template>
<input type=checkbox checked disabled value=foo/bar>
""",
    "malformed-blog-links.html": """\
<article>
  <h1>Heading One</h1>
  <p>Unclosed paragraph with <a href="https://example.com/a?x=1&y=2">link 1</a>
  <p>Second paragraph auto-closes first! <img src="/img/pic.png" alt="pic">
  <h2>Heading One</h2>
  <ul>
    <li>Item 1
    <li>Item 2 with <a href="/local/page#frag">relative link</a>
  </ul>
</article>
""",
}

# OWASP-derived XSS sanitizer torture vectors:
# Each entry specifies payloads that an allowlist sanitizer MUST neutralize:
#   - no `<script>`, `<iframe>`, `<object>`, `<embed>`, `<style>` elements
#   - no `on*` event handler attributes
#   - no `javascript:`, `vbscript:`, or dangerous `data:` URIs in `href`/`src`/`action`/`formaction`
OWASP_XSS_VECTORS: list[dict[str, str]] = [
    {"id": "xss/script-basic", "html": "<p>hi</p><script>alert(1)</script>"},
    {"id": "xss/script-mixed-case", "html": "<ScRiPt>alert(1)</ScRiPt>"},
    {"id": "xss/script-nested-strip", "html": "<scr<script>ipt>alert(1)</scr</script>ipt>"},
    {"id": "xss/img-onerror", "html": '<img src="x" onerror="alert(1)">'},
    {"id": "xss/svg-onload", "html": '<svg onload="alert(1)"><circle r="10"/></svg>'},
    {"id": "xss/a-javascript-href", "html": '<a href="javascript:alert(1)">click</a>'},
    {"id": "xss/a-javascript-caps-ws", "html": '<a href="  \tJaVaScRiPt:alert(1)">click</a>'},
    {"id": "xss/a-javascript-entity", "html": '<a href="&#106;&#97;vascript:alert(1)">click</a>'},
    {"id": "xss/a-javascript-tab-entity", "html": '<a href="java&#x09;script:alert(1)">click</a>'},
    {"id": "xss/a-vbscript", "html": '<a href="vbscript:msgbox(1)">click</a>'},
    {"id": "xss/a-data-html", "html": '<a href="data:text/html,<script>alert(1)</script>">click</a>'},
    {"id": "xss/iframe-srcdoc", "html": '<iframe srcdoc="<script>alert(1)</script>"></iframe>'},
    {"id": "xss/object-embed", "html": '<object data="javascript:alert(1)"></object><embed src="evil.swf">'},
    {"id": "xss/style-expression", "html": '<style>body{background:url("javascript:alert(1)")}</style><p>safe</p>'},
    {"id": "xss/math-xlink", "html": '<math><mi xlink:href="javascript:alert(1)">x</mi></math>'},
    {"id": "xss/form-action", "html": '<form action="javascript:alert(1)"><button formaction="javascript:alert(2)">go</button></form>'},
    {"id": "xss/details-ontoggle", "html": '<details open ontoggle="alert(1)"><summary>s</summary></details>'},
    {"id": "xss/noscript-mutation", "html": '<noscript><p title="</noscript><img src=x onerror=alert(1)>"></noscript>'},
    {"id": "xss/safe-markdown-html", "html": '<p>Safe <b>bold</b> and <a href="https://alok.blog/">Alok</a></p>'},
]


def run_cmd(
    args: list[str], cwd: Path | None = None, check: bool = True
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(args, cwd=cwd, text=True, capture_output=True, check=check)


def fetch_html5lib_tests(force: bool) -> dict[str, Any]:
    if force and HTML5LIB_TESTS_DIR.exists():
        shutil.rmtree(HTML5LIB_TESTS_DIR)
    if not HTML5LIB_TESTS_DIR.exists():
        HTML5LIB_TESTS_DIR.mkdir(parents=True, exist_ok=True)
        print(f"[fetch] Fetching html5lib/html5lib-tests ({HTML5LIB_COMMIT[:10]}) -> {HTML5LIB_TESTS_DIR}")
        run_cmd(["git", "init", "-q"], cwd=HTML5LIB_TESTS_DIR)
        run_cmd(["git", "remote", "add", "origin", HTML5LIB_REPO], cwd=HTML5LIB_TESTS_DIR)
        run_cmd(
            ["git", "fetch", "--depth", "1", "origin", HTML5LIB_COMMIT],
            cwd=HTML5LIB_TESTS_DIR,
        )
        run_cmd(["git", "checkout", "-q", "FETCH_HEAD"], cwd=HTML5LIB_TESTS_DIR)
    else:
        print(f"[fetch] html5lib-tests already exists at {HTML5LIB_TESTS_DIR}")

    sha = run_cmd(["git", "rev-parse", "HEAD"], cwd=HTML5LIB_TESTS_DIR).stdout.strip()
    tree_files = sorted((HTML5LIB_TESTS_DIR / "tree-construction").rglob("*.dat"))
    tok_files = sorted((HTML5LIB_TESTS_DIR / "tokenizer").glob("*.test"))
    return {
        "repo": HTML5LIB_REPO,
        "commit": sha,
        "tree_construction_dat_files": len(tree_files),
        "tokenizer_test_files": len(tok_files),
    }


def fetch_alok_html(force: bool) -> dict[str, Any]:
    if force and ALOK_HTML_DIR.exists():
        shutil.rmtree(ALOK_HTML_DIR)
    ALOK_HTML_DIR.mkdir(parents=True, exist_ok=True)
    fetched: list[str] = []
    failed: list[str] = []
    if shutil.which("gh") is None:
        return {"fetched_count": 0, "fetched": [], "failed": ALOK_HTML_PATHS}

    for rel in ALOK_HTML_PATHS:
        dest = ALOK_HTML_DIR / rel.replace("/", "__")
        if dest.exists() and not force:
            fetched.append(dest.name)
            continue
        proc = run_cmd(["gh", "api", f"repos/alok/alok.github.io/contents/{rel}"], check=False)
        if proc.returncode != 0:
            failed.append(rel)
            continue
        try:
            obj = json.loads(proc.stdout)
            dest.write_bytes(base64.b64decode(obj["content"]))
            fetched.append(dest.name)
        except Exception:
            failed.append(rel)
    return {"fetched_count": len(fetched), "fetched": fetched, "failed": failed}


def write_curated(force: bool) -> dict[str, Any]:
    if force and DOCS_DIR.exists():
        shutil.rmtree(DOCS_DIR)
    DOCS_DIR.mkdir(parents=True, exist_ok=True)
    written: list[str] = []
    for name, content in CURATED_HTML_DOCS.items():
        (DOCS_DIR / name).write_text(content, encoding="utf-8")
        written.append(name)
    xss_path = REAL_WORLD_DIR / "xss-vectors.json"
    xss_path.write_text(json.dumps(OWASP_XSS_VECTORS, indent=2) + "\n", encoding="utf-8")
    return {
        "curated_html_docs": written,
        "xss_vectors_count": len(OWASP_XSS_VECTORS),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Fetch html5lib-tests and real-world HTML corpora.")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()

    h5 = fetch_html5lib_tests(args.force)
    alok = fetch_alok_html(args.force)
    cur = write_curated(args.force)
    manifest = {
        "fetched_at_utc": datetime.now(timezone.utc).isoformat(),
        "html5lib_tests": h5,
        "alok_html": alok,
        "curated": cur,
    }
    (TEST_DATA_DIR / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
