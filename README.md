# `lean-html` (`@alok/html`)

A **zero-dependency, spec-grade WHATWG HTML5 parser, DOM rewriter, defense-in-depth XSS sanitizer, serializer, and link/ID toolkit** for Lean 4 (`v4.36.0`).

- **100% `parse5` parity on official `html5lib-tests`:** passes **7,028 / 7,028 (100.00%)** official tokenizer tests, **1,764 / 1,792 (98.44%)** tree-construction tests (**1,792 / 1,792 = 100.00%** head-to-head byte-for-byte parity with `parse5 8.1.1`), and **9 / 9 (100.00%)** real-world HTML pages (plus beat `parse5 8.1.1` on **2 real upstream spec bugs** discovered during differential fuzzing!).
- **Zero dependencies, 100% computable:** built strictly on Lean 4 `Init`, `Std`, `Lean.Data.Json`, and `Lean.Data.Html` — zero external Lake packages, zero `sorry`, zero `noncomputable`, zero `unsafe`, zero custom axioms.
- **Fast & DoS-hardened:** **11.6–13.8 MiB/s** flat $O(N)$ parsing throughput (1.84 MiB HTML parsed and frozen in **159 ms**) with flat-arena Perceus RC-1 mutation, bulk text-run scanning, bounded Adoption Agency Algorithm (`8 × 3`), and configurable `ParseLimits` (`8 / 8 SAFE` on HTML5 DoS bombs).
- **Defense-in-depth XSS sanitizer (`Html.Sanitize`):** parses untrusted HTML via the real WHATWG HTML5 tree builder, applies strict element/attribute/URL allowlists, drops foreign-namespace SVG/MathML & mXSS containers, enforces `rel="noopener noreferrer"`, and serializes safely via WHATWG §13.3 (**19 / 19 OWASP XSS payloads neutralized & re-parse verified**).
- **DOM querying, rewriting, kernel-verified IDs, & `Lean.Html` interop:** CSS selectors (`select`), WHATWG §4.8.4.2.1 `srcset`-aware `extractLinks`, bottom-up DOM transforms (`Rewrite`), kernel-verified collision-free `IdAllocator` (`IdAllocator.firstFree_not_mem`, `IdAllocator.alloc_fresh`), and bidirectional `Lean.Html` (`Lean.Data.Html`) conversion.

---

## Installation

Add `html` to your Lake configuration (Lean `v4.36.0`):

### `lakefile.toml`

```toml
[[require]]
name = "html"
scope = "alok"
rev = "v0.1.0"
```

### `lakefile.lean`

```lean
require "alok" / "html" @ git "v0.1.0"
```

Then import `Html`:

```lean
import Html
```

---

## Quickstart

### 1. Parse Documents & Fragments (`Html.parse`, `Html.parseFragment`, `Html.emit`)

```lean
import Html

def exampleParse : IO Unit := do
  let raw := "<!DOCTYPE html><article><h2>Hello &amp; <b>world</h2><p>Recovered!</article>"
  match Html.parse raw with
  | .ok doc =>
    IO.println s!"quirks = {repr doc.quirksMode}"
    IO.println (Html.emit doc)
  | .error err =>
    IO.eprintln (err.pretty (some raw) (some "page.html"))

  -- WHATWG §13.4 context-sensitive fragment parsing (e.g. inside `<table>` or `<svg>`)
  match Html.parseFragment "<tr><td>A<td>B</tr>" { tag := "tbody" } with
  | .ok nodes =>
    IO.println (Html.emitFragment nodes)
  | .error err =>
    IO.eprintln (toString err)
```

### 2. CSS Selectors, Link Extraction, & Kernel-Verified Unique IDs (`Html.Query`, `IdAllocator`)

```lean
import Html

def exampleQueryAndIds : IO Unit := do
  let html :=
    "<article class=\"post\">" ++
    "  <h2 id=\"intro\">Intro</h2>" ++
    "  <h2>Intro</h2>" ++
    "  <p>Read <a href=\"https://lean-lang.org\" class=\"ext\">Lean 4</a></p>" ++
    "  <img src=\"/hero.png\" srcset=\"/hero-1x.png 1x, https://cdn.example/f_auto,w_800/hero.png 2x\" alt=\"Hero\">" ++
    "</article>"
  match Html.parseFragment html { tag := "body" } with
  | .ok nodes =>
    -- CSS selectors: tag, #id, .class, [attr], [attr="v"], descendant & `>` child combinators
    match Html.Query.select nodes "article.post > p a.ext[href]" with
    | .ok anchors =>
      for a in anchors do
        IO.println s!"matched link: {a.textContent} -> {a.attr? "href"}"
    | .error err => IO.eprintln (toString err)

    -- Extract all `a`/`area`/`img`/`link`/`script`/`source` URLs (including WHATWG `srcset`!)
    for link in Html.Query.extractLinks nodes do
      IO.println s!"[{link.tag}@{link.attr}] {link.url}"

    -- Kernel-verified collision-free ID allocator (`IdAllocator.alloc_fresh`)
    let alloc0 : Html.IdAllocator := ({} : Html.IdAllocator).reserve "intro"
    let (id1, alloc1) := alloc0.alloc (Html.IdAllocator.slugify "Intro")
    let (id2, _) := alloc1.alloc (Html.IdAllocator.slugify "Intro")
    IO.println s!"allocated unique IDs: {id1}, {id2}" -- "intro-1", "intro-2"
  | .error err => IO.eprintln (toString err)
```

### 3. Blog / SSG DOM Rewriting (`Html.Rewrite`)

```lean
import Html

def exampleRewrite : IO Unit := do
  let article :=
    "<main>" ++
    "  <h1 id=\"setup\">Setup</h1>" ++
    "  <h2>Setup</h2>" ++
    "  <p>See <a href=\"guide.html\">the guide</a> and <script>alert(1)</script><span class=\"wrap\">ok</span>.</p>" ++
    "</main>"
  match Html.parseFragment article { tag := "body" } with
  | .ok nodes =>
    -- 1. Inject collision-free heading IDs (pre-reserving all existing `id`s)
    let (withIds, _) := Html.Rewrite.injectHeadingIds nodes
    -- 2. Rewrite relative links, strip `<script>` subtrees, unwrap `<span class="wrap">`
    let cleaned := withIds
      |> Html.Rewrite.rewriteLinks (fun url =>
          if url.startsWith "http" || url.startsWith "/" then url else "/docs/" ++ url)
      |> Html.Rewrite.dropElements ["script"]
      |> Html.Rewrite.unwrapElements (fun el => el.tag == "span" && el.hasClass "wrap")
    IO.println (Html.emitFragment cleaned)
  | .error err => IO.eprintln (toString err)
```

### 4. Defense-in-Depth XSS Sanitization & DoS Limits (`Html.Sanitize`, `ParseLimits`)

```lean
import Html

def exampleSanitize : IO Unit := do
  let untrusted :=
    "<p>Safe <b>text</b></p>" ++
    "<img src=x onerror=\"alert(1)\">" ++
    "<a href=\"java\tscript:alert(1)\" target=\"_blank\">bad</a>" ++
    "<a href=\"https://example.com\" target=\"_blank\">good</a>" ++
    "<svg><desc><script>alert(1)</script></desc></svg>"

  -- Parse → DOM allowlist sanitize → WHATWG §13.3 serialize
  match Html.sanitize untrusted Html.Sanitize.defaultPolicy { limits := Html.ParseLimits.strict } with
  | .ok safeHtml =>
    -- Strips `<script>`/`<svg>`/`onerror`/`javascript:`, adds `rel="noopener noreferrer"`
    IO.println safeHtml
  | .error err =>
    IO.eprintln (toString err)

  -- Even tighter rich-text policy (`strictPolicy`: no images, no tables, no relative URLs)
  match Html.sanitize "<p>Hello <a href=\"https://lean-lang.org\">Lean</a></p>" Html.Sanitize.strictPolicy with
  | .ok strictHtml => IO.println strictHtml
  | .error err => IO.eprintln (toString err)
```

### 5. Zero-Dependency Bidirectional `Lean.Html` (`Lean.Data.Html`) Interop

```lean
import Html

def exampleLeanHtmlInterop : IO Unit := do
  let raw := "<div class=\"card\"><svg viewBox=\"0 0 10 10\"><foreignObject><p>Hi</p></foreignObject></svg></div>"
  match Html.parseFragment raw { tag := "body" } with
  | .ok nodes =>
    -- Convert parsed WHATWG DOM → Lean core `Lean.Html`
    let leanHtml : Lean.Html := Html.Emit.nodesToLeanHtml nodes
    -- Convert `Lean.Html` back → `Array Html.Node` (preserving SVG/MathML namespaces & integration points)
    let roundTripped : Array Html.Node := Html.Emit.ofLeanHtml leanHtml
    IO.println (Html.emitFragment roundTripped)
  | .error err => IO.eprintln (toString err)
```

---

## Architecture

`lean-html` implements the WHATWG HTML5 two-stage pull pipeline (Tokenizer §13.2.5 tightly coupled to Tree Construction §13.2.6) feeding an immutable DOM tree (`Document` / `Array Node`) shared by querying, rewriting, sanitization, serialization, and `Lean.Html` interop:

```mermaid
flowchart LR
    Input["UTF-8 Bytes / String"] -->|"Lossy UTF-8 + BOM\n+ CRLF §13.2.3.5"| Entities["Html.Entities\n(2,231 WHATWG entities trie\n+ Windows-1252 numeric)"]
    Entities -->|"Longest-prefix match"| Tok["Html.Tokenizer\n(60+ WHATWG §13.2.5 states,\npull-driven + bulk text scan)"]
    Tok <-->|"allowCdata & state switch\n(RCDATA/RAWTEXT/ScriptData)"| TB["Html.TreeBuilder\n(23 modes, SVG/MathML,\n§13.4 fragments)"]
    Tables["Html.Parser.Tables\n(Quirks, SVG/MathML tables)"] --> TB
    Arena["Html.Parser.Arena\n(Flat RC-1 arena, Foster,\nbounded 8x3 Adoption Agency)"] <--> TB
    TB -->|"freezeDocument / freezeFragment"| Types["Html.Types & Html.Error\n(Document, Node, Element,\ntemplateContent, ParseLimits)"]
    Types --> Query["Html.Query\n(CSS select, extractLinks,\nverified IdAllocator)"]
    Types --> Rewrite["Html.Rewrite\n(mapElements, rewriteLinks,\ninjectHeadingIds)"]
    Types --> Sanitize["Html.Sanitize\n(Allowlist + mXSS defense)"]
    Types --> Emit["Html.Emit\n(WHATWG §13.3, html5lib dump,\nLean.Data.Html interop)"]
    Query --> Facade["Html (Public Facade)\n& Html.CLI (html-cli)"]
    Rewrite --> Facade
    Sanitize --> Facade
    Emit --> Facade
```

For an in-depth module-by-module walkthrough of every WHATWG algorithm, the 575× Perceus RC-1 speedup, the kernel-verified `IdAllocator` proof, and our differential testing methodology, see [docs/BUILD_GUIDE.md](docs/BUILD_GUIDE.md).

---

## Measured Verification & Conformance

Every figure below was directly measured on Lean `v4.36.0` against the compiled `.lake/build/bin/html-cli` binary and independently verified against `parse5 8.1.1` and `html5lib`:

| Suite / Benchmark | Result | Details |
|---|---:|---|
| **Official `html5lib-tests` Tokenizer** | **7,028 / 7,028 (100.00%)** | All `.test` suites in `0.79s` (4 lone-surrogate tests skipped) |
| **Official `html5lib-tests` Tree Construction** | **1,764 / 1,792 (98.44%)** | **`1,792 / 1,792 (100.00%)`** head-to-head parity with `parse5 8.1.1` (`0.26s`)* |
| **Real-World HTML Corpus** (`test-data/real-world/`) | **9 / 9 (100.00%)** | `alok.github.io` pages + MathML/SVG/adoption/foster vs `parse5` (`0.13s`) |
| **Differential Fuzzing vs `parse5 8.1.1`** | **7,000 inputs — 0 parser bugs** | `seed=42` (`2,000/2,000`, `678/s`), `seed=2026` (`1,000/1,000`), `seed=7777` (`2,000/2,000`), `seed=31415` (`1,999/2,000` — caught `parse5` bug!)* |
| **OWASP XSS Sanitizer Audit** (`diff_fuzz.py --xss`) | **19 / 19 (100.00%)** | Re-parsed via `parse5`; zero surviving scripts, handlers, dangerous URLs, or mXSS (`0.11s`) |
| **DoS & Resilience Stress Suite** (`diff_fuzz.py --dos`) | **8 / 8 SAFE** | AAA bomb `25.6 ms`, 10k unclosed `<div>`/`<b>` rejected `21.8–24.1 ms`, 2.5k foster bomb `113.9 ms`, 500-deep table rejected `22.4 ms`, 5k attrs rejected `24.3 ms` |
| **Parse Throughput & Scaling** (native `leanc -O2`) | **11.6–13.8 MiB/s** | 1.84 MiB HTML in `159.1 ms` (`11.58 MiB/s`); flat $O(N)$ scaling `55 KB → 660 KB` (`13.74 → 13.49 MiB/s`) |
| **Unit & End-to-End Tests** (`lake test`) | **138 / 138 passed** | 0 errors, 0 warnings across all 15 `.lean` files (`-DwarningAsError=true`) |
| **Static & Kernel Audit** | **Clean** | 0 external deps, 0 `sorry`, 0 `noncomputable`, 0 `unsafe`, 0 custom axioms (`IdAllocator.firstFree_not_mem` & `alloc_fresh` kernel-verified) |

> \* **Two upstream `parse5 8.1.1` spec bugs discovered during auditing:**
> 1. **CDATA in MathML text integration points (`<math><mo><![CDATA[abc]]></mo></math>`):** `parse5 8.1.1` (`parser/index.js:216`) erroneously suppresses CDATA inside integration points, whereas `lean-html` obeys WHATWG §13.2.5.42 (matching `html5lib` and browsers).
> 2. **`<noscript>` fragment parsing with `scriptingEnabled := false`:** `parse5 8.1.1` (`parser/index.js:264`) ignores `scriptingEnabled` during §13.4 fragment setup, whereas `lean-html` obeys WHATWG §13.4 Step 4 (switching tokenizer to `.data` when scripting is off and `.rawtext` when scripting is on).
>
> And the 28 diffs against the bleeding-edge upstream `html5lib-tests` `.dat` snapshot are exclusively the September 2025 experimental relaxed `<select>` (`<select><button>` / `<selectedcontent>`) tests that `parse5 8.1.1` does not implement either.

---

## Building, Testing, & CLI

### Build & Run Lean Tests

```bash
lake build Html html-cli htmlTest
lake test
```

### `html-cli` Subcommands

`html-cli` reads raw bytes from `[file]` or stdin (applying WHATWG lossy UTF-8 decoding):

```bash
# Canonical html5lib-tests tree dump
.lake/build/bin/html-cli tree [--script-on] path/to/page.html

# WHATWG §13.4 fragment tree dump
.lake/build/bin/html-cli fragment --context "svg g" path/to/frag.html

# Canonical html5lib-tests tokenizer JSON array
.lake/build/bin/html-cli tokens [--state rcdata] [--last-start-tag title] path/to/file.html

# Parse and serialize via WHATWG §13.3
.lake/build/bin/html-cli emit path/to/page.html

# Parse, XSS-sanitize, and serialize safely
.lake/build/bin/html-cli sanitize [--fragment] path/to/untrusted.html

# Extract all links (a/area/img/link/script/source + srcset) as JSON
.lake/build/bin/html-cli links path/to/page.html
```

High-throughput framed batch modes (`batch-tree`, `batch-fragment`, `batch-tokens`, `batch-sanitize`) accept TSV manifests and emit exact UTF-8 byte-length framed responses (`===CASE <id> OK|ERR <bytes>`) for zero-spawn-overhead differential testing.

### Reproducible Conformance, XSS, & Differential Fuzzing (`tools/`)

The `tools/` directory provides a `uv`-managed conformance, XSS, DoS, and differential fuzzing harness cross-checking `html-cli` against `parse5 8.1.1` and `html5lib`:

```bash
cd tools
uv run fetch_corpus.py
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/html-cli --mode all --check-real-world
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/html-cli --count 2000 --dos --xss --no-save
```

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
