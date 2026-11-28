# `lean-html` (`@alok/html`) — Complete Developer & Build Guide

This guide documents the architecture, WHATWG HTML5 invariants, performance engineering (including the 575× Perceus refcount-1 speedup), formal verification proofs, XSS/DoS security defenses, and differential-testing methodology behind `lean-html`. It is written so a Lean 4 developer can understand every module in depth — or rebuild an equivalent spec-grade HTML5 library from scratch.

---

## 1. Background & Surrounding Ecosystem

### 1.1 Why WHATWG HTML5 Is Fundamentally Different from XML

Unlike XML 1.0 (which is strict and rejects malformed documents with a fatal error), **HTML5 (WHATWG Living Standard §13.2)** is a **total error-recovering parser**: every arbitrary byte sequence maps deterministically to a concrete DOM tree. Achieving browser-faithful parity requires implementing two tightly coupled state machines:

1. **Tokenizer (§13.2.5)** — 60+ states driven by character-by-character transitions, including RCDATA (`<title>`, `<textarea>`), RAWTEXT (`<style>`, `<xmp>`, `<iframe>`, `<noembed>`, `<noframes>`), multi-level escaped Script Data (`<!-- <script> ... </script> -->`), CDATA sections (legal *only* inside foreign SVG/MathML content), DOCTYPE quirks triggers, and all 2,231 named character references (§13.5) with Windows-1252 numeric remapping (§13.2.5.80).
2. **Tree Builder (§13.2.6)** — 23 insertion modes, a stack of open elements, a list of active formatting elements (with the Noah's Ark 3-duplicate cap and the Adoption Agency Algorithm for misnested `<b><i></b></i>` tags), Foster Parenting for misplaced content inside `<table>`, separate `<template>` `DocumentFragment` storage (`templateContent`), and Foreign Content rules (§13.2.6.5) switching between HTML, SVG, and MathML namespaces with camelCase tag/attribute adjustments and integration points.

Crucially, **the tokenizer and tree builder cannot run as decoupled batch passes**:
- Opening `<script>`, `<style>`, `<title>`, `<textarea>`, `<plaintext>`, or `<noscript>` (when scripting is on) forces the Tree Builder to immediately switch the Tokenizer's state before the very next character is scanned.
- Whether `<![CDATA[...]]>` starts a CDATA section or a bogus comment depends on whether the Tree Builder's **adjusted current node** is in a foreign namespace (SVG or MathML) at that exact moment.

`lean-html` therefore uses a **pull-driven tokenizer** (`Tokenizer.nextToken (st : State) (allowCdata : Bool)`) called directly by `TreeBuilder.runTreeBuilder`, while also exposing a standalone batch `Html.tokenize` API for testing all 7,028 official tokenizer test cases.

### 1.2 Lean 4 Reservoir Packaging Anatomy

To be cleanly indexed by [Reservoir](https://reservoir.lean-lang.org) (`@alok/html`), the repository satisfies every inclusion and metadata requirement:
- `lean-toolchain`: pinned to `leanprover/lean4:v4.36.0`.
- `lakefile.toml`: sets `name = "html"`, `version = "0.1.0"`, `license = "Apache-2.0"`, `licenseFiles = ["LICENSE"]`, `readmeFile = "README.md"`, `reservoir = true`, `defaultTargets = ["Html"]`, `testDriver = "htmlTest"`, and `[leanOptions] autoImplicit = false`.
- `lake-manifest.json`: committed at repo root (`"packages": []`, zero external dependencies).
- `LICENSE`: verbatim SPDX Apache-2.0 text so GitHub detects `Apache-2.0`.
- `.github/workflows/ci.yml`: builds `Html`, `html-cli`, `htmlTest`, runs `lake test`, verifies zero warnings / zero `sorry` / zero `noncomputable` / zero `unsafe` / standard axioms only, and smoke-tests `html-cli`.

---

## 2. Module DAG & Layering

```text
Html/Error.lean            (Layer 0: Pos, Span, ErrorKind, HtmlError, ParseLimits)
        │
Html/Types.lean            (Layer 0: Namespace, QuirksMode, DocType, Attr, Node/Element,
        │                   FragmentContext, Token, TokenizerState, ParseOptions)
       ╱ ╲
      ▼   ▼
Entities  Query            (Layer 1A: Parser Stack     |  Layer 1B: DOM & Tooling Stack)
   │        │   ╲
   ▼        ▼    ▼
Tokenizer Rewrite Emit     (Emit also provides html5lib dumps & Lean.Data.Html interop)
   │  ╲            │
   │   ▼           │
   │ Tables        │
   │   │           │
   │   ▼           │
   │ Arena         │
   └───┴───► TreeBuilder
                 │
                 ▼
            Html/Sanitize.lean (Parses via TreeBuilder, allowlists DOM, emits via Emit)
                 │
                 ▼
             Html.lean         (Clean top-level facade)
                 │
                 ▼
         Html/CLI.lean + Main.lean + Test.lean
```

Every production module is:
- **Zero-dependency** (`Init`, `Std`, `Lean.Data.Json`, and `Lean.Data.Html` only),
- **100% computable** (zero `noncomputable`, zero `unsafe`, zero `@[extern]`),
- **`sorry`-free and custom-axiom-free** (verified via `#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only),
- **Warning-free** with `autoImplicit = false` and `lake lean <file> -- -DwarningAsError=true`.

---

## 3. Module-by-Module Deep Dive

### 3.1 `Html/Error.lean` & `Html/Types.lean` (Layer 0 Foundation)

#### `Html/Error.lean`
- **`ErrorKind`**: Because HTML5 parse errors are recoverable per WHATWG, `HtmlError` is reserved strictly for hard operational failures: `.encoding`, `.limit` (DoS caps), `.decode` (invalid CSS selector syntax), and `.invalidFragment` (bad fragment context string).
- **`ParseLimits`**: Centralizes all 8 DoS limits with `.default`, `.strict`, and `.permissive` presets:
  - `maxInputBytes` (16 MiB default / 1 MiB strict)
  - `maxDepth` (512 / 64 — enforced during `freezeDocument` / `freezeFragment`)
  - `maxNodes` (250,000 / 20,000 — enforced in `TBState.allocNode`)
  - `maxAttributesPerElement` (1,024 / 128 — enforced in `Tokenizer.finishAttr` & `mergeMissingAttrs`)
  - `maxOpenElements` (512 / 64 — enforced in `TBState.insertForeignElement`)
  - `maxActiveFormatting` (256 / 64 — enforced in `pushActiveFormatting` / `pushFormattingMarker`)
  - `maxAdoptionOuter := 8` and `maxAdoptionInner := 3` (WHATWG standard AAA iteration bounds)
- **`HtmlError.pretty`**: Renders aligned line numbers, source excerpts, and `^`/`^^^` carets.

#### `Html/Types.lean`
- **`Node` & `Element`**: Mutually recursive DOM model (`element`, `text`, `comment`, `doctype`). Crucially, HTML `<template>` elements store their template contents in `templateContent : Option (Array Node)` separate from `children : Array Node`, faithfully modeling the WHATWG `DocumentFragment` semantics required by `html5lib-tests` (`content` subtrees) and §13.3 serialization.
- **Total structural `BEq`**: Explicit mutually recursive `Node.beq` / `Node.beqList` / `Element.beq` (since Lean cannot auto-derive `BEq` on nested `Array Node` inside `mutual` inductives).
- **`Attr`**: Stores `(name, value, ns : Option String)` where foreign attributes hold `ns := some "xlink" | "xml" | "xmlns"`. Exposes `html5libKey` (`"xlink href"`) for exact `html5lib-tests` sorting/dumping and `serializedName` (`"xlink:href"`, collapsing `xmlns:xmlns` to `"xmlns"`) for WHATWG §13.3 HTML emission and `Lean.Html` conversion.

---

### 3.2 `Html/Entities.lean` (All 2,231 WHATWG §13.5 Entities & Windows-1252 Decoding)

#### O(len) Flat Trie CAF
WHATWG §13.5 specifies **2,231 named character references**: 2,125 semicolon-terminated entries (`&amp;`, `&CounterClockwiseContourIntegral;`, multi-code-point ligatures like `&NotEqualTilde;` → `U+2242 U+0338`) and 106 legacy semicolon-optional entries (`&amp`, `&copy`, `&nbsp`, etc.).

Storing 2,231 separate Lean constructor literals bloats compilation and binary init time. Instead, `Html/Entities.lean`:
1. Encodes all 2,231 entries across 9 compact flat string chunks (`"name\tdecoded\n..."`), keeping Lean elaboration instant.
2. Compiles them once at startup into a flat arena trie (`entityTrie : Array TrieNode`, where each node has a small sorted child edge array + `value : Option String`).
3. Performs **O(len) longest-prefix matching** (`matchNamed? (src : String) (len pos : Nat) (inAttribute : Bool)`) directly over `String.Pos.Raw` with zero allocations.

#### The WHATWG §13.2.5.73 Attribute Boundary Rule
Inside attribute values (`inAttribute = true`), a **legacy match without a trailing `;`** (e.g., `href="?a=1&copy=2"` or `href="?a=1&reg2=3"`) MUST be rejected if the character immediately following the matched name is `'='` or an ASCII alphanumeric (`[0-9A-Za-z]`). `matchNamed?` enforces this exact rule during prefix matching, so `&copy=2` remains literal `&copy=2` in attributes while `&copy;` decodes to `©`.

#### Windows-1252 Numeric Character References (§13.2.5.80)
`decodeNumericCodePoint (cp : Nat) : Char` implements the full WHATWG numeric reference table:
- `0x00`, surrogates `0xD800..0xDFFF`, and `> 0x10FFFF` → `U+FFFD` (`'\uFFFD'`).
- All 27 defined Windows-1252 C1 code points in `0x80..0x9F` (`0x80 → €`, `0x82 → ‚`, ..., `0x9F → Ÿ`) are remapped accurately, while the 5 undefined slots (`0x81`, `0x8D`, `0x8F`, `0x90`, `0x9D`) pass through as Unicode scalars per WHATWG.
- Saturated accumulation in `Tokenizer.lean` (capping `charRefCode` at `0x110000`) prevents `Nat` big-integer DoS on inputs like `&#999999999999999999999;`.

---

### 3.3 `Html/Tokenizer.lean` (WHATWG §13.2.5 Pull-Driven State Machine)

#### Lossy UTF-8 Decoding & BOM Semantics
`decodeUtf8Lossy (bytes : ByteArray) (limits : ParseLimits) (stripBom : Bool := false)` enforces `limits.maxInputBytes`, takes a zero-overhead fast path via `String.fromUTF8?` when valid, and otherwise runs a **WHATWG Encoding Standard maximal-subpart UTF-8 decoder** replacing every invalid byte sequence with `U+FFFD` (never crashing or aborting on raw web bytes).

A subtle spec detail caught by `html5lib-tests` (`domjs.test#24` `"\uFEFFfoo\uFEFFbar"`):
- `parseDocumentBytes` and `parseFragmentBytes` pass `stripBom := true` (WHATWG decoding strips a single leading UTF-8 BOM `EF BB BF` before preprocessing).
- `tokenizeBytes` passes `stripBom := false` because raw tokenizer tests pass pre-decoded Unicode strings where `\uFEFF` must remain an emitted character token.

#### Input Preprocessing (§13.2.3.5)
`preprocessInput` normalizes `\r\n` and bare `\r` to `\n`, with a zero-copy fast path (`if !s.contains '\r' then s`) so Unix-newline HTML files incur zero allocation.

#### Full 60+ State Machine
`InternalState` implements every state in WHATWG §13.2.5:
- Text modes: `data`, `rcdata`, `rawtext`, `scriptData`, `plaintext`, plus all 14 escaped and double-escaped `scriptData` states (accurately tracking `<!-- <script> ... </script> -->` transitions!).
- Tags & attributes: `tagOpen`, `endTagOpen`, `tagName`, `beforeAttrName`, `attrName`, `afterAttrName`, `beforeAttrValue`, `attrValueDoubleQuoted`/`SingleQuoted`/`Unquoted`, `afterAttrValueQuoted`, `selfClosingStartTag`. Duplicate attributes follow WHATWG first-occurrence-wins, end-tag attributes are silently discarded, and `limits.maxAttributesPerElement` is enforced on every attribute commit.
- Comments & DOCTYPEs: all 11 comment states (including `--!>`, abrupt-closing `<!-->` / `<!--->`), `bogusComment`, and all 15 DOCTYPE states (setting `forceQuirks` cleanly on EOF/missing name/malformed public or system IDs).
- CDATA sections: `markupDeclarationOpen` enters `cdataSection` iff `allowCdata == true` (controlled dynamically by `TreeBuilder`); otherwise `<![CDATA[...` enters `bogusComment`.
- Character references: `charRef` → `namedCharRef` / `numericCharRef` (`hex`/`dec`), flushing either into `curAttrVal` (when `returnState.isInAttrValue`) or into the `pending : Array Token` queue.

**Result:** **7,028 / 7,028 (100.00%)** on `html5lib-tests/tokenizer/*.test`.

---

### 3.4 `Html/Parser/Tables.lean`, `Html/Parser/Arena.lean`, & `Html/TreeBuilder.lean`

#### `Html/Parser/Tables.lean`
Centralizes all static WHATWG §13.2.6 lookup tables:
- Special elements, default/button/list-item/table/select scope barriers, implied end tags (standard & thorough), and foreign breakout tags.
- All **36 SVG camelCase tag name adjustments** (`altglyph` → `altGlyph`, `foreignobject` → `foreignObject`, `fegaussianblur` → `feGaussianBlur`, etc.).
- All **58 SVG camelCase attribute adjustments** (`viewbox` → `viewBox`, `preserveaspectratio` → `preserveAspectRatio`, etc.), MathML `definitionurl` → `definitionURL`, and all **11 foreign namespace attribute adjustments** (`xlink:*`, `xml:*`, `xmlns`, `xmlns:xlink`).
- Complete **DOCTYPE quirks & limited-quirks tables** (55 quirks public-ID prefixes, 57 exact quirks public IDs, 3 limited-quirks prefixes, 2 conditional public-ID prefixes, 4 quirks system IDs).

#### `Html/Parser/Arena.lean` (Flat Arena DOM & Perceus RC-1 Mutation)
Naive tree builders representing a DOM as recursive `inductive Node` values struggle with HTML5 because **Foster Parenting** and the **Adoption Agency Algorithm (AAA)** require moving already-inserted nodes across arbitrary ancestors and coalescing adjacent text nodes.

`Arena.lean` solves this with a **flat integer-indexed arena**:
```lean
abbrev NodeId := Nat

inductive ArenaNode where
  | document (children : Array NodeId)
  | doctype (dt : DocType)
  | comment (data : String)
  | text (data : String)
  | element (tag : String) (ns : Namespace) (attrs : Array Attr)
            (children : Array NodeId) (templateContent : Option NodeId)
            (parent : Option NodeId)
```
Every node gets a stable `NodeId := st.nodes.size`:
- **O(1) parent lookup & reparenting** (`parent : Option NodeId`) for Foster Parenting and AAA Steps 13–17.
- **O(1) text coalescing** (`findPrevTextNode?` checks the last child of `(container, beforeOpt)` and appends directly into the existing `.text` slot).
- **Bounded Adoption Agency Algorithm (`runAdoptionAgency`)**: Implements WHATWG §13.2.6.4.7 Steps 1–19 faithfully, strictly bounded by `maxAdoptionOuter := 8` and `maxAdoptionInner := 3`, plus Noah's Ark 3-entry deduplication in `pushActiveFormatting`.
- **Linear-time arena freezing (`freezeDocument` / `freezeFragment`)**: Walks reachable `NodeId`s once at the end, enforcing `limits.maxDepth` and producing the clean immutable `Html.Document` / `Array Html.Node`.

#### Performance Engineering Case Study: The **575×** Perceus RC-1 Speedup (`91.6 s → 159.1 ms`)

During benchmarking on a 1.84 MiB (`1,932,076` bytes, 6,000 `<article>` blocks) HTML file (`bench_2mb.html`), our initial tree builder took **91.6 seconds (0.02 MiB/s)** — catastrophic $O(N^2)$ behavior even though every algorithm was asymptotically $O(N)$!

Inspecting `.lake/build/ir/Html/TreeBuilder.c` pinpointed the exact Lean 4 Perceus culprit in seconds:

```lean
-- BEFORE (O(N^2)!): `while` with `let mut st` + early `return`
private def dispatchToken (stInit : TBState) (tok : Token) : Except HtmlError (Bool × TBState) := do
  let mut st := stInit
  while guard < 128 do
    let res ← stepHtmlMode st.mode st tok
    match res with
    | .done st' => return (false, st')
    ...
```

Because `dispatchToken` used a `while` loop with an early `return`, Lean's `do`-elaborator lifted the loop body into `repeatM_erased` + a continuation closure `___lam__0` that **captured the previous `st`**, emitting:
```c
lean_inc(v_fst_10135_); // RC(st) becomes 2 BEFORE EVERY stepHtmlMode call!
v___x = stepHtmlMode(v_mode, v_fst_10135_, v_tok);
```
Because `TBState` entered every handler with **refcount = 2**, `lean_is_exclusive(v_st)` was ALWAYS `false` inside `allocNode`, `appendChildRaw`, and `insertChar` — causing `lean_array_set` / `lean_array_push` to **deep-copy the entire `st.nodes` array and text `String` on every single character**!

Three surgical fixes eliminated the quadratic blowup and multiplied throughput by **575×**:
1. **Tail-recursive `dispatchTokenLoop` & `runTreeBuilder`:** Replacing `while`+early-`return` with plain tail recursion guarantees `TBState` moves through every call at **RC = 1** (and eliminates `ForInStep` heap allocations per token). We also separated read-only stack searches from mutation in `handleInBody` / `handleForeignContent` end-tag loops.
2. **Closure-free `@[noinline]` in-place arena updaters:** Direct `appendCharToNode`, `appendStrToNode`, `setParentPtr`, and `appendChildRaw` detach both `st.nodes` (`{ st with nodes := #[] }`) AND the target slot (`arr.set! nid (.comment "")`) before mutating the inner `String` or `Array NodeId`, keeping inner refcounts strictly `1` with zero closure allocation.
3. **Spec-identical bulk text-run fast path (`Tokenizer.State.takeTextRun` + `TBState.insertText`):** In `runTreeBuilder`, when in HTML `.inBody` (`.data` state) or `.text` (`.rcdata`/`.rawtext`/`.scriptData`) with no pending tokens, `!allowCdata`, and `!ignoreNextLf`, `takeTextRun` scans directly up to `<`, `\x00` (or `&`), extracts the entire text span in one `memcpy` (`String.Pos.Raw.extract`), calls `reconstructActiveFormatting` once, coalesces the whole chunk into the text node via `appendStrToNode`, and updates `framesetOk` in a single pass.

Measured impact on identical hardware (native `leanc -O2`):

| Benchmark | Before (`while` RC=2) | After (RC=1 + bulk text) | Speedup |
|---|---:|---:|---:|
| `bench_2mb.html` (1.84 MiB, 6,000 `<article>`s) | `91,600 ms` (`0.02 MiB/s`) | **`159.1 ms` (`11.58 MiB/s`)** | **575×** |
| Scaling `n=500` (55 KB) | superlinear | `3.82 ms` (`13.74 MiB/s`) | — |
| Scaling `n=1500` (165 KB) | superlinear | `11.52 ms` (`13.66 MiB/s`) | — |
| Scaling `n=3000` (330 KB) | superlinear | `22.84 ms` (`13.78 MiB/s`) | — |
| Scaling `n=6000` (660 KB) | superlinear | `46.66 ms` (`13.49 MiB/s`) | flat $O(N)$ |

#### Subtle WHATWG Edge Cases & Upstream `parse5 8.1.1` Bugs
1. **Foster-parented `<meta>`/`<title>` inside `<table>` (`tests7.dat#1,#7,#8`):** When `inTable` processes an "anything else" token using `inBody` rules with `fosterParenting := true`, `inBody` may delegate `<meta>`/`<title>`/`<style>`/`<script>` to `inHead`. `handleInTableFoster` explicitly preserves `fosterParenting := true` across that `.reprocessAs .inHead` delegation before resetting `fosterParenting := false`.
2. **CDATA inside MathML text integration points (`<math><mo><![CDATA[abc]]></mo></math>`):** Per WHATWG §13.2.5.42, CDATA sections are enabled whenever the adjusted current node is not in the HTML namespace (`ns != .html`). Independent fuzzing (`seed=31415`) revealed a bug in `parse5 8.1.1` (`parser/index.js:216`) that wrongly checks `!_isIntegrationPoint`; `lean-html` matches WHATWG and `html5lib`.
3. **`<noscript>` fragment parsing with `scriptingEnabled := false`:** Per WHATWG §13.4 Step 4, a `<noscript>` context enters `.rawtext` only when `scriptingEnabled = true`, and `.data` otherwise. Independent fragment testing caught `parse5 8.1.1` (`parser/index.js:264`) ignoring `scriptingEnabled`; `lean-html` obeys the spec.

---

### 3.5 `Html/Query.lean` & `Html/Rewrite.lean` (Total Traversals, Selectors, & Verified `IdAllocator`)

#### Structurally Terminating Tree Traversals
Every tree walker in `Query.lean`, `Rewrite.lean`, `Sanitize.lean`, and `Emit.lean` is **100% total (zero `partial`)**, using three tiny structural `sizeOf` lemmas (`sizeOf_element_lt`, `sizeOf_children_lt`, `sizeOf_templateContent_lt`) with lexicographic termination measures `(sizeOf nodes, nodes.size - i)`.

#### CSS Selectors & WHATWG `srcset` Parsing
- `Query.select` parses comma-separated complex selectors (`*`, `tag`, `#id`, `.class`, `[attr]`, `[attr="val"]`, compound conjunctions, descendant space, and `>` child combinators) into right-to-left `ComplexSelector` plans and evaluates them in a single DFS carrying the ancestor stack (`ancestors : List Element`).
- `Query.parseSrcsetCandidates` implements WHATWG §4.8.4.2.1 `srcset` image candidate splitting, tracking parenthesized descriptors and stripping trailing commas cleanly so embedded URL commas (e.g., Cloudinary transforms `https://cdn/f_auto,w_800/a.png 2x` or `data:` URIs) are never mangled.

#### Kernel-Verified Collision-Free `IdAllocator`
Inspired by real static-site heading anchor generation (`GwernPort/Html/IdAllocator.lean`), `IdAllocator` proves in Lean's kernel — with zero `sorry` and zero extra axioms — that allocated IDs **never collide** with any existing or previously allocated ID:

```lean
theorem firstFree_not_mem (base : String) (taken : List String) (start : Nat) :
    firstFree base taken start ∉ taken

theorem alloc_fresh (a : IdAllocator) (requested : String) :
    (a.alloc requested).1 ∉ a.taken
```

Proof chain in `Html/Query.lean`:
1. `parseDecRev_natToDecRev` proves decimal rendering has a left inverse (`parseDecRev (natToDecRev n) = n`).
2. `natToDec_inj` lifts injectivity to `String`.
3. `candidate_inj` proves `candidate base : Nat → String` (`0 ↦ base`, `k+1 ↦ "{base}-{k+1}"`) is injective (using string length for `0` vs `k+1` and `List.append_cancel_left` for `m+1` vs `n+1`).
4. `firstFreeAux_not_mem` proves by induction on `fuel = taken.length` (via pigeonhole erasure `rem.erase (candidate base n)`) that within at most `taken.length + 1` probes, an unused candidate *must* be found!

`Rewrite.injectHeadingIds` first calls `collectExistingIds` to reserve every `id` attribute already present anywhere in the DOM, then assigns `slugify`-derived unique IDs to every `<h1>..<h6>` lacking one.

---

### 3.6 `Html/Sanitize.lean` (Defense-in-Depth OWASP & mXSS Sanitization)

Regex-based HTML sanitizers are famously vulnerable to browser mutation XSS (mXSS) and parser differentials. `Html/Sanitize.lean` follows the gold-standard **Parse → Sanitize DOM → Serialize** architecture:

1. **Real WHATWG parsing first:** `Sanitize.sanitizeFragment` parses raw HTML using `TreeBuilder.parseFragment` so obfuscated entities (`&#x6a;avascript:`), broken quotes, misnested formatting tags, and `<noscript>`/`<svg>`/`<math>` namespace switches are already resolved exactly as a browser resolves them.
2. **Foreign-namespace & mXSS subtree drop:** Any non-HTML node (`el.ns != .html`, i.e., `<svg>` / `<math>`) and all active/raw-text/mXSS container tags (`script`, `style`, `iframe`, `object`, `embed`, `applet`, `noscript`, `template`, `textarea`, `title`, `xmp`, `noembed`, `noframes`, `plaintext`, `base`, `meta`, `link`) have their **entire subtree dropped** (including raw text payload). Unlisted benign tags are safely unwrapped.
3. **Hard-blocked attributes & URL sanitization:**
   - All foreign-namespaced attributes (`a.ns.isSome`, e.g., `xlink:href`), all event handlers (`on*`), and `srcdoc` are unconditionally stripped regardless of policy.
   - `isSafeUrl` strips **all ASCII control characters & whitespace (`0x00..0x20`, `0x7F`)** before lowercasing and extracting the scheme before the first `/`, `?`, or `#` — defeating `java\tscript:`, `\x01javascript:`, and whitespace-padded schemes. Rejects `javascript:`, `vbscript:`, and `data:` (unless `allowDataImages = true` with an explicit safe raster MIME: `image/png;`, `image/jpeg;`, `image/gif;`, `image/webp;`).
   - Multi-URL attributes (`srcset` via `Query.parseSrcsetCandidates`, `ping` via ASCII-whitespace splitting) sanitize every individual candidate URL.
   - `enforceNoOpener` strips any explicit `opener` token and enforces `rel="noopener noreferrer"` on `<a target="_blank">`.
4. **Comment & DOCTYPE hardening:** Even when `stripComments := false`, `sanitizeCommentData` neutralizes `>` and trailing `-`/`!` to prevent `<!-- ... -->` breakout; `sanitizeDocType` restricts DOCTYPE names to ASCII alphanumerics.
5. **Verified against 19 OWASP XSS / mXSS payloads** by re-parsing `html-cli sanitize` output through `parse5 8.1.1` and asserting zero surviving `<script>`, `on*`, `javascript:`, `data:text/html`, or SVG/MathML elements (**19 / 19 neutralized**).

---

### 3.7 `Html/Emit.lean` (WHATWG §13.3 Serialization & `Lean.Html` Interop)

- **WHATWG §13.3 serialization (`emitDocument`, `emitNodes`, `emitNode`)**:
  - Escapes `&` → `&amp;`, `\u00A0` → `&nbsp;`, `<` → `&lt;`, `>` → `&gt;` in normal text (plus `"` → `&quot;` in attributes).
  - Emits HTML void elements (`area`, `base`, `br`, `col`, `embed`, `hr`, `img`, `input`, `link`, `meta`, `param`, `source`, `track`, `wbr`, etc.) with no closing tag.
  - Emits children of raw-text elements (`style`, `script`, `xmp`, `iframe`, `noembed`, `noframes`, `plaintext`) unescaped.
  - Serializes HTML `<template>` children from `templateContent` so round-tripping preserves template fragments faithfully.
- **Test-suite formatters**: `renderHtml5libDocument` / `renderHtml5libFragment` (sorted attributes, `svg`/`math` namespace prefixes, `<template>` `content` indentation) and `renderHtml5libTokensJson` (coalescing adjacent `.character` tokens and enforcing first-wins attribute JSON maps).
- **Bidirectional `Lean.Html` (`Lean.Data.Html`) interop**:
  - `documentToLeanHtml` / `nodesToLeanHtml` / `nodeToLeanHtml` convert parsed WHATWG DOM trees into Lean core's `Lean.Html` (e.g., for Verso or static site components).
  - `ofLeanHtml` converts `Lean.Html` back to `Array Html.Node`, automatically tracking `<svg>` / `<math>` namespace entry, HTML integration points (`foreignObject`, `desc`, `title`, and MathML `annotation-xml` with `encoding="text/html"` / `"application/xhtml+xml"`), foreign `xlink:`/`xml:`/`xmlns:` attribute prefixes, and `<template>` `templateContent`.

---

## 4. Differential Testing, Fuzzing, & Security Verification (`tools/`)

The `tools/` directory implements an automated, `uv`-managed multi-oracle verification suite:

1. **Corpus fetching (`tools/fetch_corpus.py`)**: Pins the official `html5lib-tests` repository (`tree-construction/*.dat`, `tokenizer/*.test`) plus 9 real-world HTML pages (live blog articles, MathML/SVG documents, Adoption Agency & Foster Parenting torture pages) in `test-data/`.
2. **Oracle & batch protocol (`tools/oracle.py`, `tools/suite_runner.py`)**:
   - Drives `parse5 8.1.1` (Node.js) and `html5lib` (Python) as independent gold-standard reference oracles.
   - Executes `html-cli` in framed batch mode (`===CASE <id> OK|ERR <utf8_byte_len>\n<payload>\n`) to run all **7,028 tokenizer tests in 0.79s**, all **1,792 tree-construction tests in 0.26s**, and all **9 real-world pages in 0.13s** with zero per-test process-spawn overhead.
3. **Grammar + mutation differential fuzzer (`tools/diff_fuzz.py`)**:
   - Generates adversarial HTML5 mixing misnested formatting tags (`<b>`, `<i>`, `<a>`, `<u>`), tables (`<table>`, `<tr>`, `<td>`, `<caption>`, `<colgroup>`), `<template>`, `<select>`, foreign `<svg>`/`<math>` with integration points (`<foreignObject>`, `<annotation-xml>`, `<mo>`), CDATA, comments, DOCTYPE quirks, entities, and raw byte mutations.
   - Includes a `ddmin` test-case shrinker to automatically minimize any discrepancy against `parse5 8.1.1`.
   - Embeds the **8-case HTML5 DoS Stress Suite** (`--dos`) and the **19-payload OWASP XSS / mXSS Re-Parse Audit** (`--xss`).

### Full Verification Checklist (One-Shot Reproduction)

```bash
# 1. Build all targets with zero warnings
lake build Html html-cli htmlTest
for f in Html.lean Html/*.lean Html/Parser/*.lean Main.lean Test.lean; do
  lake lean "$f" -- -DwarningAsError=true
done

# 2. Run 138 Lean unit & end-to-end integration tests
lake test

# 3. Verify zero forbidden keywords
rg -n '\b(sorry|noncomputable|axiom|unsafe)\b' Html.lean Html/ Main.lean Test.lean

# 4. Run full official html5lib-tests, real-world corpus, 2,000-case diff fuzz, DoS, & XSS audits
cd tools
uv run fetch_corpus.py
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/html-cli --mode all --check-real-world
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/html-cli --count 2000 --dos --xss --no-save
```
