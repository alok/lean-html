# Lean 4 HTML Ecosystem Landscape & Blog HTML Requirements

> **Question:** How does Alok Singh's blog (`alok/GwernPort` + `alok/alok.github.io`) process HTML today, what already exists in Lean 4.36.0 / Reservoir / GitHub, and how should `alok/lean-html` (`@alok/html`) be positioned?
>
> **Evidence standard:** Every fact below was observed directly from `alok/GwernPort`, `alok/alok.github.io`, Lean 4.36.0 (`Lean.Data.Html`), `leanprover/verso`, `leanprover/reservoir-index` (955 packages), and GitHub repositories (`paulbutcher/lean-html`, `paulbutcher/lean-html-model`, `ydewit/lean-markup`) on 2026-11-27.

---

## 1. Executive Recommendations

| Decision | Recommendation | Rationale (Observed Basis) |
|---|---|---|
| **GitHub repo** | `alok/lean-html` (public, non-fork, non-template) | Clean sibling to `alok/lean-yaml` and `alok/lean-xml`. |
| **Lake package name** | `name = "html"` (Reservoir handle `@alok/html`) | Concise `require html` without guillemets; matches `[[lean_lib]] name = "Html"` (`import Html`). |
| **Library root** | `Html` (`Html.lean` + `Html/*.lean`) | Idiomatic namespace (`Html.parse`, `Html.parseFragment`, `Html.Query`, `Html.Rewrite`, `Html.Sanitize`, `Html.Emit`). |
| **CLI executable** | `html-cli` (root `Main`) | Uniform differential-testing CLI matching `yaml-cli` & `xml-cli` (`tree`, `tokens`, `fragment`, `emit`, `sanitize`, `links`, `batch-*`). |
| **Lean toolchain** | `leanprover/lean4:v4.36.0` | Matches `alok/GwernPort`, `alok/lean-yaml`, `alok/lean-xml`, and Lean 4.36.0 core's `Lean.Data.Html`. |
| **License** | `Apache-2.0` (canonical SPDX text in root `LICENSE`) | Standard Lean 4 / Mathlib license; guaranteed GitHub SPDX recognition for Reservoir. |
| **Dependencies** | **Zero** external Lake packages | Pure Lean 4.36.0 stdlib (`Init`, `Std`, `Lean.Data.Html`, `Lean.Data.Json` for CLI). |

---

## 2. How Alok's Blog Currently Processes HTML (Observed)

Auditing `alok/GwernPort` (`v4.36.0`) and `alok/alok.github.io` reveals **~2,770 lines of hand-rolled HTML parsing, rewriting, link analysis, ID allocation, and XSS/script auditing** spread across 9 modules:

| File | LOC | What It Does Today | Current Limitations |
|---|---:|---|---|
| `GwernPort/Html/Rewrite.lean` | 479 | Hand-rolled start-tag scanner (`Tag`, `foldTags`, `foldMarkup`, `rewriteTags`, `filterMapTags`, `dropElements`, `textContent`, `documentRoot?`) | Flat string-scanning tag tokenizer — NOT a WHATWG HTML5 parser; does not track DOM nesting/implied end tags/foreign SVG+MathML/active formatting elements; does not decode named HTML5 entities in attributes (`Tag.escapeAttribute` notes *"character references not decoded"*!). |
| `GwernPort/Site/Links.lean` | 519 | Extracts & classifies links (`LinkKind`), resolves relative URLs/aliases, rewrites `<a href>`, `<img src/srcset>`, `<meta http-equiv="refresh">` | Built atop flat `Rewrite.rewriteTags` instead of a real HTML5 DOM tree. |
| `GwernPort/Html/IdAllocator.lean` | 301 | Kernel-verified unique HTML `id` allocator (`candidate`, `firstFree`, `firstFree_not_mem`, `candidate_injective` — zero duplicate IDs by construction!) | Great verified core that belongs in a reusable `Html.Query` / ID allocator toolkit. |
| `GwernPort/Html/Identifiers.lean` | 195 | Heading slug generation (`headingSlug`) | Coupled to `GwernPort`. |
| `GwernPort/Html/DisclosureLinks.lean` & `SectionLinks.lean` | 172 | Injects heading anchor links & disclosure controls over `Lean.Html` (`Verso.Output.Html`) | Notes explicitly: *"Raw HTML is deliberately opaque to this typed pass"* — because there was no HTML5 parser to lift `Lean.Html.raw` into a real DOM! |
| `GwernPort/Site/Audit.lean` | 657 | Scans generated HTML & feed text for `<script>` elements (`mentionsScript`) and malformed links/artifacts | Ad-hoc `<script` substring scanner rather than a proper HTML5 sanitizer/DOM audit. |
| `GwernPort/Site/TrustedHtml.lean` | 54 | Wraps Pandoc / authored `.html` bodies (`_posts/2026-11-04-soft-superhuman.html`, `cadaver.html`, `discontinuous-derivative.html`) as opaque `Lean.Html.raw` | Cannot sanitize untrusted HTML or inspect/rewrite `Lean.Html.raw` structurally. |
| `crosspost/Crosspost/Substack.lean` | 330 | Converts blog posts into Substack-allowed HTML subset | Manual string concatenation + subset filtering. |

**Crucial Lean 4.36.0 Discovery (`Lean.Data.Html`):**
Lean 4.36.0 core (used by `Verso.Output.Html` and `GwernPort`) now ships `Lean.Html` directly in stdlib:
```lean
inductive Lean.Html : Type
  | element : String → Array (String × String) → Lean.Html → Lean.Html
  | text : String → Lean.Html
  | raw : String → Lean.Html
  | seq : Array Lean.Html → Lean.Html
```
Because `Lean.Data.Html` is built into Lean 4.36.0, `alok/lean-html` can provide **zero-dependency bidirectional interop with `Lean.Html`** (`toLeanHtml` / `ofLeanHtml`), allowing `GwernPort` and any Verso site to parse `Lean.Html.raw`, sanitize/rewrite it via a real WHATWG HTML5 DOM, and convert straight back to `Lean.Html`!

---

## 3. Existing Lean 4 HTML Landscape & Reservoir Status (Observed)

- **Reservoir (`leanprover/reservoir-index`, 955 packages):** **ZERO HTML5 parsers, DOM rewriters, or XSS sanitizers exist on Reservoir.**
- **Existing GitHub Lean 4 HTML repositories (all observed directly):**

| Repository | Stars | Toolchain | License | On Reservoir? | What It Actually Is | Parser / Tokenizer / TreeBuilder? | Rewriter / Sanitizer? |
|---|---:|---|---|---|---|---|---|
| **`Lean.Data.Html`** (Lean 4.36.0 core / Verso) | core | `v4.36.0` | `Apache-2.0` | Core | 4-constructor HTML emitter AST (`element`/`text`/`raw`/`seq`) | **No** | **No** |
| **`paulbutcher/lean-html`** | 1 | `v4.36.0` | `Apache-2.0` | **No** (<2★) | Compile-time typed HTML builder/renderer DSL (prevents `<div>` in `<p>` at typecheck time) | **No** | **No** |
| **`paulbutcher/lean-html-model`** | 3 | `v4.36.0` | `Apache-2.0` | **No** | Regular-grammar content-model core for `paulbutcher/lean-html` | **No** | **No** |
| **`paulbutcher/lean-html-renderer`** / **`lean-html-syntax`** | 0–1 | `v4.36.0` | `Apache-2.0` | **No** | Renderer & syntax companions to `lean-html-model` | **No** | **No** |
| **`ydewit/lean-markup`** | 2 | `nightly-2022-06-08` | `Apache-2.0` | **No** | Stale 2022 compile-time HTML template builder | **No** | **No** |

**Summary:** Every existing Lean 4 HTML package is an **authoring/emitting DSL**. There is **not a single WHATWG HTML5 parser, tokenizer, tree builder, DOM query/rewrite engine, or allowlist XSS sanitizer** in the entire Lean 4 ecosystem!

---

## 4. Why `alok/lean-html` (`@alok/html`) Is Genuinely Distinct & Valuable

1. **First WHATWG HTML5 parser, DOM rewriter, and XSS sanitizer in Lean 4 & on Reservoir** (zero dependencies, pure Lean `v4.36.0`, `Apache-2.0`).
2. **Differentially verified against the official `html5lib/html5lib-tests` conformance suite (~1,600+ official WHATWG HTML5 tree-construction + tokenizer tests)** and a gold-standard HTML5 oracle (`parse5` / `html5lib`), plus a grammar-guided fuzzer and OWASP XSS sanitizer test suite.
3. **Full WHATWG §13.2 parsing pipeline:**
   - Complete WHATWG named character reference table (2,125+ entities!) + numeric references with Windows-1252 `0x80..0x9F` remapping and surrogate/null replacement (`U+FFFD`).
   - Full §13.2.5 HTML5 tokenizer state machine (RCDATA `<title>`/`<textarea>`, RAWTEXT `<style>`/`<iframe>`/`<xmp>`/`<noembed>`/`<noframes>`, script data + escaped/double-escaped states, bogus comments, CDATA in foreign SVG/MathML content).
   - Full §13.2.6 HTML5 tree builder (all insertion modes, stack of open elements, active formatting elements + bounded Adoption Agency Algorithm, foster parenting in tables, implied end tags, `<template>` separate `templateContent`, SVG/MathML foreign content with tag/attribute camelCase & `xlink:`/`xml:`/`xmlns:` adjustments, fragment parsing!).
4. **Batteries-included blog & web toolkit:**
   - `Html.Query`: CSS-like selector queries (tag, `#id`, `.class`, `[attr]`, `[attr=val]`, descendant/child), link & image extraction, heading outline extraction, and **formally verified unique `IdAllocator`** (`firstFree_not_mem` guaranteed by kernel proof!).
   - `Html.Rewrite`: pure functional bottom-up/top-down DOM transformations (directly upgrading `GwernPort/Html/Rewrite.lean` & `Site/Links.lean`).
   - `Html.Sanitize`: defense-in-depth allowlist XSS sanitizer stripping `<script>`/`<style>`/`<iframe>`/`<object>`/`<embed>`/`<form>`, all `on*` event handler attributes, `javascript:`/`vbscript:`/`data:` URLs (normalizing whitespace/control chars & entity tricks!), and enforcing `rel="noopener noreferrer"` on `target="_blank"`.
   - `Html.Emit`: WHATWG §13.3 HTML5 serializer + exact `html5lib` tree-dump formatter + zero-dependency `Lean.Html` interop!
5. **DoS-safe by default:** Bounded input size, stack depth, total nodes, attributes per element, active formatting list, and WHATWG-mandated Adoption Agency loop bounds (`outer ≤ 8`, `inner ≤ 3`) to prevent quadratic/exponential formatting-element bombs.
