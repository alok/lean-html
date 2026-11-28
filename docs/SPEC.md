# `lean-html` (`@alok/html`) — Architecture & Frozen Interface Specification

> **Status:** Frozen contract for parallel implementation (`html-parser`, `html-api`, `oracle`).
> **Target Toolchain:** `leanprover/lean4:v4.36.0` (all frozen types verified via `lean --stdin`).
> **Dependencies:** **Zero** external Lake packages (`Init`, `Std`, `Lean.Data.Html`, plus `Lean.Data.Json` for CLI/tokens).
> **License:** `Apache-2.0` (canonical SPDX text in root `LICENSE`).
> **Rules:** All production Lean definitions MUST be computable (`noncomputable` forbidden), `sorry`-free, custom-axiom-free, and safe against untrusted/adversarial HTML (adoption-agency bombs, 10,000 unclosed tags, foster-parenting bombs, huge attributes, invalid UTF-8/NUL/surrogates, XSS vectors).

---

## 1. Package Configuration & Reservoir Metadata

### 1.1 `lean-toolchain`

```text
leanprover/lean4:v4.36.0
```

### 1.2 `lakefile.toml`

```toml
name = "html"
version = "0.1.0"
description = "Zero-dependency WHATWG HTML5 parser, DOM rewriter, XSS sanitizer, serializer, and link/ID toolkit for Lean 4"
keywords = ["html", "html5", "whatwg", "parser", "dom", "sanitizer", "xss", "web"]
license = "Apache-2.0"
licenseFiles = ["LICENSE"]
readmeFile = "README.md"
reservoir = true
defaultTargets = ["Html"]
testDriver = "htmlTest"

[leanOptions]
autoImplicit = false

[[lean_lib]]
name = "Html"

[[lean_exe]]
name = "html-cli"
root = "Main"

[[lean_exe]]
name = "htmlTest"
root = "Test"
```

---

## 2. Module DAG & Parallel Worker Ownership

Every module has **exactly one owner** so `html-parser`, `html-api`, and `oracle` run in parallel with **zero file conflicts**:

```text
                         Html/Error.lean        (Layer 0 — frozen foundation)
                                │
                         Html/Types.lean        (Layer 0 — frozen foundation)
                        ╱               ╲
      ┌────────────────┘                 └────────────────────────┐
      ▼                                                           ▼
Html/Entities.lean     [html-parser]                   Html/Query.lean      [html-api]
      │                                                           │
      ▼                                                           ▼
Html/Tokenizer.lean    [html-parser]                   Html/Rewrite.lean    [html-api]
      │                                                           │
      ▼                                                           ▼
Html/TreeBuilder.lean  [html-parser]                   Html/Sanitize.lean   [html-api]
      │                                                           │
      │                                                           ▼
      │                                                Html/Emit.lean       [html-api]
      └──────────────────────────┬────────────────────────────────┘
                                 ▼
                             Html.lean          [integration / html-api]
                                 │
                                 ▼
                    Html/CLI.lean + Main.lean   [integration / html-api]
```

### Parallel Build Independence Rule

- **Layer 0 (`Html/Error.lean`, `Html/Types.lean`)** is written once from §§3–4 below, alongside frozen-signature stubs for `Html/Entities.lean`, `Html/Tokenizer.lean`, `Html/TreeBuilder.lean`.
- **`html-parser` worker** owns ONLY `Html/Entities.lean`, `Html/Tokenizer.lean`, `Html/TreeBuilder.lean` (and optional `Html/Parser/*.lean` submodules).
- **`html-api` worker** owns ONLY `Html/Query.lean`, `Html/Rewrite.lean`, `Html/Sanitize.lean`, `Html/Emit.lean`, `Html.lean`, `Html/CLI.lean`, `Main.lean`, `Test.lean`.
- **`oracle` worker** owns ONLY `tools/`, `test-data/`, `.gitignore`.

---

## 3. Layer 0: `Html/Error.lean` (Frozen Contract)

Imports: none (`Init` only).

```lean
namespace Html

/-- 1-based line and column (Unicode scalar values), plus 0-based UTF-8 byte offset. -/
structure Pos where
  line : Nat := 1
  col : Nat := 1
  offset : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Half-open source span `[start, stop)`. -/
structure Span where
  start : Pos := {}
  stop : Pos := {}
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Hard operational failure categories (note: HTML5 parse errors are recoverable per WHATWG
    and do not fail parsing unless a resource/DoS limit or invalid fragment context is hit). -/
inductive ErrorKind where
  | encoding
  | limit
  | decode
  | invalidFragment
  deriving Repr, BEq, DecidableEq, Inhabited

structure HtmlError where
  kind : ErrorKind := .limit
  message : String
  pos : Pos := {}
  span : Option Span := none
  deriving Repr, BEq, Inhabited

/-- Resource & DoS protection limits enforced across tokenization and tree construction. -/
structure ParseLimits where
  maxInputBytes : Nat := 16 * 1024 * 1024    -- 16 MiB
  maxDepth : Nat := 512                       -- max DOM tree nesting depth
  maxNodes : Nat := 250_000                   -- max total DOM nodes
  maxAttributesPerElement : Nat := 1024       -- max attributes per element
  maxOpenElements : Nat := 512                -- max stack of open elements
  maxActiveFormatting : Nat := 256            -- max active formatting elements list
  maxAdoptionOuter : Nat := 8                 -- WHATWG §13.2.6.4.7 outer loop bound (8)
  maxAdoptionInner : Nat := 3                 -- WHATWG §13.2.6.4.7 inner loop bound (3)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ParseLimits
def default : ParseLimits := {}
def strict : ParseLimits := {
  maxInputBytes := 1 * 1024 * 1024
  maxDepth := 64
  maxNodes := 20_000
  maxAttributesPerElement := 128
  maxOpenElements := 64
  maxActiveFormatting := 64
  maxAdoptionOuter := 8
  maxAdoptionInner := 3
}
def permissive : ParseLimits := {
  maxInputBytes := 128 * 1024 * 1024
  maxDepth := 1024
  maxNodes := 5_000_000
  maxAttributesPerElement := 16_384
  maxOpenElements := 1024
  maxActiveFormatting := 512
  maxAdoptionOuter := 8
  maxAdoptionInner := 3
}
end ParseLimits

def ErrorKind.label : ErrorKind → String
def HtmlError.mkAt (kind : ErrorKind) (pos : Pos) (message : String) : HtmlError
def HtmlError.pretty (e : HtmlError) (source : Option String := none)
    (fileName : Option String := none) : String

instance : ToString Pos
instance : ToString HtmlError

end Html
```

---

## 4. Layer 0: `Html/Types.lean` (Frozen Contract)

Imports: `Html.Error`, `Lean.Data.Html`.

```lean
namespace Html

/-- WHATWG HTML5 DOM element namespaces (§13.2.6). -/
inductive Namespace where
  | html
  | svg
  | mathml
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Document quirks mode set by the DOCTYPE token per WHATWG §13.2.6.4.1. -/
inductive QuirksMode where
  | noQuirks
  | limitedQuirks
  | quirks
  deriving Repr, BEq, DecidableEq, Inhabited

/-- HTML5 DOCTYPE node. `forceQuirks` corresponds to `!correctness` in `html5lib-tests`. -/
structure DocType where
  name : Option String := none
  publicId : Option String := none
  systemId : Option String := none
  forceQuirks : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An HTML/SVG/MathML attribute.
    For foreign attributes (SVG/MathML), `ns` holds `"xlink"`, `"xml"`, or `"xmlns"`
    (matching WHATWG §13.2.6.5 and `html5lib-tests` tree dump `prefix localname="val"`). -/
structure Attr where
  name : String
  value : String
  ns : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Attr

/-- Rendered key for sorting and `html5lib` tree dumps: `name` or `"{ns} {name}"`. -/
def html5libKey (a : Attr) : String :=
  match a.ns with
  | some pfx => s!"{pfx} {a.name}"
  | none => a.name

/-- Rendered attribute name for HTML5 serialization: `name` or `"{ns}:{name}"`. -/
def serializedName (a : Attr) : String :=
  match a.ns with
  | some pfx =>
    if pfx == "xmlns" && a.name == "xmlns" then "xmlns" else s!"{pfx}:{a.name}"
  | none => a.name

end Attr

mutual
  /-- A WHATWG HTML5 DOM tree node. -/
  inductive Node where
    | element (el : Element)
    | text (content : String)
    | comment (content : String)
    | doctype (dt : DocType)
    deriving Repr, Inhabited

  /-- An HTML, SVG, or MathML element.
      For HTML `<template>` elements (`ns == .html && tag == "template"`), WHATWG §13.2.6
      places template contents in a separate `DocumentFragment` (`templateContent := some #[...]`)
      rather than regular `children`. -/
  structure Element where
    tag : String
    ns : Namespace := .html
    attrs : Array Attr := #[]
    children : Array Node := #[]
    templateContent : Option (Array Node) := none
    deriving Repr, Inhabited
end

/-- Total, `sorry`-free structural equality on `Node` and `Element`. -/
mutual
  def Node.beq : Node → Node → Bool
  def Node.beqList : List Node → List Node → Bool
  def Element.beq : Element → Element → Bool
end

instance : BEq Node := ⟨Node.beq⟩
instance : BEq Element := ⟨Element.beq⟩

/-- A parsed HTML5 document. -/
structure Document where
  quirksMode : QuirksMode := .noQuirks
  children : Array Node := #[]
  deriving Repr, BEq, Inhabited

/-- Context element for WHATWG §13.4 HTML fragment parsing. -/
structure FragmentContext where
  tag : String := "body"
  ns : Namespace := .html
  deriving Repr, BEq, DecidableEq, Inhabited

namespace FragmentContext

/-- Parse `html5lib-tests` `#document-fragment` context strings:
    - `"div"`, `"body"`, `"table"` → `{ tag := ..., ns := .html }`
    - `"svg g"`, `"svg path"` → `{ tag := ..., ns := .svg }`
    - `"math mi"`, `"math annotation-xml"` → `{ tag := ..., ns := .mathml }` -/
def parse? (s : String) : Option FragmentContext

end FragmentContext

/-- Tokens produced by the WHATWG §13.2.5 HTML5 tokenizer. -/
inductive Token where
  | doctype (dt : DocType)
  | startTag (name : String) (attrs : Array Attr) (selfClosing : Bool := false)
  | endTag (name : String)
  | comment (data : String)
  | character (c : Char)
  | eof
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Initial tokenizer states used by fragment parsing and `html5lib-tests/tokenizer/*.test`. -/
inductive TokenizerState where
  | data
  | rcdata
  | rawtext
  | scriptData
  | plaintext
  | cdataSection
  deriving Repr, BEq, DecidableEq, Inhabited

structure ParseOptions where
  /-- Whether `<noscript>` content is parsed as RAWTEXT (scripting enabled) or HTML (scripting off).
      Note: `html5lib-tests` defaults to `scriptingEnabled := false` unless `#script-on` is specified! -/
  scriptingEnabled : Bool := false
  limits : ParseLimits := {}
  deriving Repr, BEq, DecidableEq, Inhabited

end Html
```

---

## 5. Layer 1A: `Html/Entities.lean`, `Html/Tokenizer.lean`, `Html/TreeBuilder.lean` (Owned by `html-parser`)

### 5.1 `Html/Entities.lean` (WHATWG §13.5 Named & Numeric Character References)

```lean
namespace Html.Entities

/-- Lookup a WHATWG §13.5 named character reference (longest-prefix match on entity table).
    Input starts immediately after `&` (without leading `&`).
    Returns `(decodedString, bytesConsumed, endedWithSemicolon)` when matched.
    Must handle both semicolon-terminated (`&amp;`, `&mdash;`, `&NotEqualTilde;`, two-codepoint
    entities like `&acE;`) AND legacy semicolon-less references (`&amp`, `&copy`, etc.)
    with WHATWG attribute-value boundary rules (`inAttribute : Bool`)! -/
def matchNamed? (input : String) (pos : String.Pos.Raw) (inAttribute : Bool) :
    Option (String × Nat × Bool)

/-- Decode a numeric character reference (`&#...;` / `&#x...;`) with WHATWG §13.2.5.80
    Windows-1252 `0x80..0x9F` remapping (`0x80 → €`, `0x93 → “`, etc.), `0x00 → U+FFFD`,
    surrogates `0xD800..0xDFFF → U+FFFD`, and `> 0x10FFFF → U+FFFD`. -/
def decodeNumericCodePoint (n : Nat) : Char

end Html.Entities
```

### 5.2 `Html/Tokenizer.lean` (WHATWG §13.2.5 HTML5 Tokenizer)

```lean
namespace Html.Tokenizer

/-- Tokenize a UTF-8 HTML5 string starting in `initialState` (with optional `lastStartTag`
    for appropriate-end-tag matching in RCDATA/RAWTEXT/script states).
    Performs WHATWG §13.2.3.5 preprocessing (`\r\n` → `\n`, `\r` → `\n`) and enforces
    `limits.maxInputBytes` / `limits.maxAttributesPerElement`. -/
def tokenize (input : String)
    (initialState : TokenizerState := .data)
    (lastStartTag : Option String := none)
    (limits : ParseLimits := {}) :
    Except HtmlError (Array Token)

/-- Decode bytes (UTF-8 with invalid bytes replaced by `U+FFFD` per WHATWG encoding rules,
    or UTF-8 BOM stripped) and tokenize. -/
def tokenizeBytes (bytes : ByteArray)
    (initialState : TokenizerState := .data)
    (lastStartTag : Option String := none)
    (limits : ParseLimits := {}) :
    Except HtmlError (Array Token)

end Html.Tokenizer
```

**Tokenizer requirements:**
- Full WHATWG §13.2.5 state machine: Data, RCDATA (`<title>`, `<textarea>`), RAWTEXT (`<style>`, `<xmp>`, `<iframe>`, `<noembed>`, `<noframes>`, `<noscript>` when scripting enabled), Script Data (+ escaped + double-escaped states!), PLAINTEXT, Tag open/name/attrs (double-quoted, single-quoted, unquoted, duplicate attribute ignored — first wins!), Self-closing start tag, Bogus comment, Markup declaration open, Comment (`<!--`, `<!-->`, `<!--->`), DOCTYPE (public/system IDs, `forceQuirks`), CDATA section (in foreign content ONLY; treated as bogus comment in HTML content!), Character references (named + numeric).
- ASCII case-folding of tag and attribute names to lowercase; NUL (`\x00`) replacement with `U+FFFD` in RCDATA/RAWTEXT/script/comment/tag/attr/DOCTYPE.

### 5.3 `Html/TreeBuilder.lean` (WHATWG §13.2.6 HTML5 Tree Construction + §13.4 Fragment Parser)

```lean
namespace Html.TreeBuilder

/-- Parse a full HTML5 document string into `Document`. -/
def parseDocument (input : String) (opts : ParseOptions := {}) :
    Except HtmlError Document

/-- Parse raw bytes into `Document` (strips UTF-8 BOM, replaces invalid UTF-8 sequences with `U+FFFD`,
    enforces `opts.limits.maxInputBytes`). -/
def parseDocumentBytes (bytes : ByteArray) (opts : ParseOptions := {}) :
    Except HtmlError Document

/-- Parse an HTML5 fragment in `ctx` (WHATWG §13.4) returning top-level child `Array Node`. -/
def parseFragment (input : String) (ctx : FragmentContext := {}) (opts : ParseOptions := {}) :
    Except HtmlError (Array Node)

/-- ByteArray variant of `parseFragment`. -/
def parseFragmentBytes (bytes : ByteArray) (ctx : FragmentContext := {}) (opts : ParseOptions := {}) :
    Except HtmlError (Array Node)

end Html.TreeBuilder
```

**Tree Builder requirements:**
- All WHATWG §13.2.6 insertion modes: `initial`, `beforeHtml`, `beforeHead`, `inHead`, `inHeadNoscript`, `afterHead`, `inBody`, `text`, `inTable`, `inTableText`, `inCaption`, `inColumnGroup`, `inTableBody`, `inRow`, `inCell`, `inSelect`, `inSelectInTable`, `inTemplate`, `afterBody`, `inFrameset`, `afterFrameset`, `afterAfterBody`, `afterAfterFrameset`.
- **Stack of open elements** + **scope checks** (`inScope`, `inListItemScope`, `inButtonScope`, `inTableScope`, `inSelectScope`).
- **List of active formatting elements** + **Adoption Agency Algorithm** (§13.2.6.4.7, strictly bounded by `limits.maxAdoptionOuter = 8` and `limits.maxAdoptionInner = 3` + Noah's Ark clause: at most 3 identical formatting elements in same marker scope!).
- **Foster parenting** (§13.2.6.1) for misnested text/elements inside `<table>`/`<tbody>`/`<thead>`/`<tfoot>`/`<tr>`.
- **Implied end tags** (`<p>`, `<li>`, `<dt>`, `<dd>`, `<option>`, `<optgroup>`, `<rt>`, `<rp>`, `<td>`, `<th>`, `<tr>`, etc.) and void elements (`area`, `base`, `br`, `col`, `embed`, `hr`, `img`, `input`, `link`, `meta`, `source`, `track`, `wbr`).
- **`<template>`** element creating separate `templateContent` fragment + template insertion mode stack.
- **Foreign content (SVG & MathML)** (§13.2.6.5):
  - MathML integration points (`mi`, `mo`, `mn`, `ms`, `mtext`) and HTML integration points (`svg/foreignObject`, `svg/desc`, `svg/title`, `math/annotation-xml` with `encoding="text/html"` or `"application/xhtml+xml"`).
  - SVG tag-name camelCase adjustments (`lineargradient` → `linearGradient`, `foreignobject` → `foreignObject`, `viewbox` attr → `viewBox`, etc.), MathML attribute adjustment (`definitionurl` → `definitionURL`), foreign attribute namespace adjustments (`xlink:href`, `xml:lang`, `xml:space`, `xmlns`, `xmlns:xlink`).
  - Breakout elements returning from foreign content to HTML (`b`, `big`, `blockquote`, `body`, `br`, `center`, `code`, `dd`, `div`, `dl`, `dt`, `em`, `embed`, `h1`..`h6`, `head`, `hr`, `i`, `img`, `li`, `listing`, `menu`, `meta`, `nobr`, `ol`, `p`, `pre`, `ruby`, `s`, `small`, `span`, `strong`, `strike`, `sub`, `sup`, `table`, `tt`, `u`, `ul`, `var`, `<font color|face|size>`).
- **Adjacent text node coalescing** inside every element and fragment.
- **DoS safety:** enforce `limits.maxDepth`, `limits.maxNodes`, `limits.maxOpenElements`, `limits.maxActiveFormatting` cleanly returning `ErrorKind.limit` (never stack-overflowing or hanging on 10,000 unclosed tags or adoption-agency bombs!).

---

## 6. Layer 1B: `Html/Query.lean`, `Html/Rewrite.lean`, `Html/Sanitize.lean`, `Html/Emit.lean` (Owned by `html-api`)

### 6.1 `Html/Query.lean` (DOM Queries, Selectors, Link Extraction & Verified `IdAllocator`)

```lean
namespace Html

structure ExtractedLink where
  tag : String        -- e.g. "a", "img", "link", "script", "source", "area"
  attr : String       -- e.g. "href", "src"
  url : String
  text : String := "" -- visible text content for <a> / alt text for <img>
  deriving Repr, BEq, DecidableEq, Inhabited

structure HeadingEntry where
  level : Nat         -- 1..6
  id? : Option String
  text : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Simple CSS-like selector AST: `tag`, `#id`, `.class`, `[attr]`, `[attr=val]`,
    compound selectors (`a.external[href]`), descendant (`A B`), child (`A > B`). -/
inductive SimpleSelector where
  | any
  | tag (name : String)
  | id (value : String)
  | cls (name : String)
  | hasAttr (name : String)
  | attrEq (name value : String)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Element

def attr? (el : Element) (name : String) : Option String
def hasAttr (el : Element) (name : String) : Bool
def hasClass (el : Element) (cls : String) : Bool
def classes (el : Element) : Array String
def setAttr (el : Element) (name value : String) : Element
def removeAttr (el : Element) (name : String) : Element
def addClass (el : Element) (cls : String) : Element
def textContent (el : Element) : String

end Element

namespace Query

def findAll (nodes : Array Node) (pred : Element → Bool) : Array Element
def findFirst? (nodes : Array Node) (pred : Element → Bool) : Option Element
def byTag (nodes : Array Node) (tag : String) : Array Element
def byId? (nodes : Array Node) (id : String) : Option Element
def byClass (nodes : Array Node) (cls : String) : Array Element
/-- Query using a CSS selector string (supports `tag`, `#id`, `.class`, `[attr]`, `[attr="v"]`,
    compound selectors, space descendant combinator, and `>` direct child combinator). -/
def select (nodes : Array Node) (selector : String) : Except HtmlError (Array Element)
def extractLinks (nodes : Array Node) : Array ExtractedLink
def extractHeadings (nodes : Array Node) : Array HeadingEntry
def textContent (nodes : Array Node) : String

end Query

/-- Kernel-verified unique HTML `id` allocator (inspired by `GwernPort/Html/IdAllocator.lean`).
    Guarantees every allocated ID is unique and avoids any reserved IDs. -/
structure IdAllocator where
  taken : List String := []
  deriving Repr, Inhabited

namespace IdAllocator
def slugify (text : String) : String
def candidate (base : String) : Nat → String
def firstFree (base : String) (taken : List String) (start : Nat := 0) : String
def alloc (alloc : IdAllocator) (requested : String) : String × IdAllocator
theorem firstFree_not_mem (base : String) (taken : List String) (start : Nat) :
    firstFree base taken start ∉ taken
end IdAllocator

end Html
```

### 6.2 `Html/Rewrite.lean` (Pure Functional DOM Transformations — Upgrading `GwernPort/Html/Rewrite.lean`)

```lean
namespace Html.Rewrite

/-- Map every `Element` bottom-up (children rewritten first, then parent). -/
def mapElements (f : Element → Element) (nodes : Array Node) : Array Node

/-- Filter-map every `Node` bottom-up (`none` removes the node; `some n` replaces it). -/
def filterMapNodes (f : Node → Option Node) (nodes : Array Node) : Array Node

/-- Expand each `Node` into 0, 1, or more nodes (e.g. unwrapping tags or injecting anchor links). -/
def flatMapNodes (f : Node → Array Node) (nodes : Array Node) : Array Node

/-- Drop all elements matching any tag name in `tags` (ASCII case-insensitive), along with their subtrees. -/
def dropElements (tags : List String) (nodes : Array Node) : Array Node

/-- Unwrap elements matching `pred` (keep their children, drop the wrapper tag). -/
def unwrapElements (pred : Element → Bool) (nodes : Array Node) : Array Node

/-- Convenience document wrappers. -/
def mapDocumentElements (f : Element → Element) (doc : Document) : Document
def filterMapDocument (f : Node → Option Node) (doc : Document) : Document

end Html.Rewrite
```

### 6.3 `Html/Sanitize.lean` (Defense-in-Depth Allowlist XSS Sanitizer)

```lean
namespace Html

structure SanitizePolicy where
  /-- Allowed HTML tag names (lowercase). All unlisted tags are either stripped or dropped. -/
  allowedTags : Array String
  /-- Tags whose ENTIRE subtree (including text content!) must be dropped (`script`, `style`,
      `iframe`, `object`, `embed`, `applet`, `noscript`, `template`, `textarea`, `title`, `xmp`). -/
  dropSubtreeTags : Array String
  /-- Global attributes allowed on any allowed element (e.g. `id`, `class`, `title`, `lang`, `dir`, `role`). -/
  globalAttrs : Array String
  /-- Per-tag additional allowed attributes (e.g. `("a", #["href", "rel", "target"])`, `("img", #["src", "alt", "width", "height", "loading"])`). -/
  tagAttrs : Array (String × Array String)
  /-- Allowed URL schemes for URL attributes (`href`, `src`, `action`, `formaction`, `poster`, `cite`). -/
  allowedSchemes : Array String := #["http", "https", "mailto"]
  allowRelativeUrls : Bool := true
  allowDataImages : Bool := false
  stripComments : Bool := true
  /-- Automatically add `rel="noopener noreferrer"` when `<a target="_blank">` is present. -/
  enforceNoOpener : Bool := true
  /-- Allow `data-*` and `aria-*` attributes. -/
  allowDataAttrs : Bool := false
  allowAriaAttrs : Bool := true
  deriving Repr, Inhabited

namespace Sanitize

/-- Safe default policy for blog/comment/Markdown HTML (headings, paragraphs, lists, tables,
    links, images, code blocks, blockquotes, inline formatting; blocks all scripts/handlers/dangerous URLs). -/
def defaultPolicy : SanitizePolicy

/-- Strict policy for user-supplied rich text (no images, no forms, minimal formatting). -/
def strictPolicy : SanitizePolicy

/-- Check whether a URL value is safe under `policy`:
    strips leading/trailing ASCII whitespace & control chars (`\x00..\x20`), decodes ASCII
    control/tab/newline obfuscation (`java\tscript:`), rejects `javascript:`, `vbscript:`,
    `data:` (unless `allowDataImages` + safe raster MIME), and any scheme not in `allowedSchemes`. -/
def isSafeUrl (policy : SanitizePolicy) (raw : String) : Bool

/-- Sanitize a parsed `Array Node` (fragment) or `Document`. Always strips:
    - All `on*` event handler attributes (case-insensitive),
    - `style` attribute unless explicitly allowlisted,
    - `srcdoc`, `formaction`, `xlink:href` with unsafe schemes,
    - Non-allowlisted namespaces (drops foreign `<svg>`/`<math>` unless explicitly allowed, preventing mXSS!). -/
def sanitizeNodes (policy : SanitizePolicy := defaultPolicy) (nodes : Array Node) : Array Node
def sanitizeDocument (policy : SanitizePolicy := defaultPolicy) (doc : Document) : Document

/-- End-to-end convenience: parse HTML fragment, sanitize, and re-serialize safely via WHATWG §13.3. -/
def sanitizeFragment (html : String) (policy : SanitizePolicy := defaultPolicy)
    (opts : ParseOptions := {}) : Except HtmlError String

end Sanitize
end Html
```

### 6.4 `Html/Emit.lean` (WHATWG §13.3 Serializer + `html5lib` Tree Dump + `Lean.Html` Interop)

```lean
namespace Html.Emit

/-- Escape text node content per WHATWG §13.3 (`&` → `&amp;`, `\u00A0` → `&nbsp;` optional, `<` → `&lt;`, `>` → `&gt;`). -/
def escapeText (s : String) : String

/-- Escape double-quoted attribute value per WHATWG §13.3 (`&`, `"`, `<`, `>`). -/
def escapeAttr (s : String) : String

/-- Whether an HTML tag is a void element per WHATWG §13.1.2
    (`area`, `base`, `basefont`, `bgsound`, `br`, `col`, `embed`, `frame`, `hr`, `img`,
     `input`, `keygen`, `link`, `meta`, `param`, `source`, `track`, `wbr`). -/
def isVoidElement (tag : String) : Bool

/-- Serialize `Node` / `Array Node` / `Document` per WHATWG §13.3 HTML5 serialization rules:
    - Void elements emit `<tag ...>` (no closing tag),
    - Raw-text elements (`style`, `script`, `xmp`, `iframe`, `noembed`, `noframes`, `plaintext`)
      emit child text unescaped,
    - `<template>` emits `templateContent` inside `<template>...</template>`,
    - All other text & attribute values safely escaped. -/
def emitNode (n : Node) : String
def emitNodes (nodes : Array Node) : String
def emitDocument (doc : Document) : String

/-- Render a parsed `Document` or fragment in exact `html5lib-tests` tree-dump format
    (for byte-for-byte differential verification against `html5lib-tests` & `parse5`):
    - Each line starts with `"| "` + `2 * depth` spaces,
    - Elements: `<tag>`, `<svg tag>`, `<math tag>`,
    - Attributes at `depth + 1` sorted lexicographically by `Attr.html5libKey`,
    - HTML `<template>` emits `content` at `depth + 1` and `templateContent` at `depth + 2`,
    - Text: `"raw content"` (verbatim, no escaping),
    - Comment: `<!-- content -->`,
    - DOCTYPE: `<!DOCTYPE name>` or `<!DOCTYPE name "pub" "sys">` or `<!DOCTYPE >`. -/
def renderHtml5libDocument (doc : Document) : String
def renderHtml5libFragment (nodes : Array Node) : String

/-- Render tokenizer output as `html5lib-tests/tokenizer/*.test` JSON array string
    (coalescing adjacent `.character` tokens into `["Character", "..."]`). -/
def renderHtml5libTokensJson (tokens : Array Token) : String

/-- Zero-dependency bidirectional interop with Lean 4.36.0's core `Lean.Html` (`Verso.Output.Html`). -/
def nodeToLeanHtml (n : Node) : Lean.Html
def nodesToLeanHtml (nodes : Array Node) : Lean.Html
def documentToLeanHtml (doc : Document) : Lean.Html
def ofLeanHtml (h : Lean.Html) : Array Node

end Html.Emit
```

---

## 7. Layer 2: `Html.lean` Facade & `Html/CLI.lean` + `Main.lean`

### 7.1 `Html.lean` Top-Level Public API

```lean
namespace Html

def parse (input : String) (opts : ParseOptions := {}) : Except HtmlError Document
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except HtmlError Document
def parseFragment (input : String) (ctx : FragmentContext := {}) (opts : ParseOptions := {}) :
    Except HtmlError (Array Node)
def parseFragmentBytes (bytes : ByteArray) (ctx : FragmentContext := {}) (opts : ParseOptions := {}) :
    Except HtmlError (Array Node)
def tokenize (input : String) (state : TokenizerState := .data)
    (lastStartTag : Option String := none) (limits : ParseLimits := {}) :
    Except HtmlError (Array Token)
def emit (doc : Document) : String
def emitFragment (nodes : Array Node) : String
def sanitize (input : String) (policy : SanitizePolicy := Sanitize.defaultPolicy)
    (opts : ParseOptions := {}) : Except HtmlError String

end Html
```

### 7.2 `Html/CLI.lean` & `Main.lean` — Exact Protocol Aligned with `oracle`

`Main.lean`:
```lean
import Html.CLI
def main (args : List String) : IO UInt32 := Html.CLI.main args
```

#### Single-Input Subcommands

Read raw bytes from `[file]` if provided, else stdin (`readBinToEnd`):

| Subcommand | Stdout on Success (Exit `0`) | On Error (Exit `1`) |
|---|---|---|
| `html-cli tree [--script-on] [file]` | `Emit.renderHtml5libDocument doc` (trailing `\n`) | `HtmlError` to stderr |
| `html-cli fragment --context <ctx> [--script-on] [file]` | `Emit.renderHtml5libFragment nodes` (trailing `\n`) | `HtmlError` to stderr |
| `html-cli tokens [--state <state>] [--last-start-tag <tag>] [file]` | `Emit.renderHtml5libTokensJson tokens` + `\n` | `HtmlError` to stderr |
| `html-cli emit [file]` | `Emit.emitDocument doc` | `HtmlError` to stderr |
| `html-cli sanitize [--fragment] [file]` | Sanitized HTML (`Sanitize.sanitizeFragment` / `sanitizeDocument`) | `HtmlError` to stderr |
| `html-cli links [file]` | Compact JSON array of `ExtractedLink` objects + `\n` | `HtmlError` to stderr |

*`--state` values for `tokens`:* `data` (default), `rcdata`, `rawtext`, `script-data` (or `scriptData`), `plaintext`, `cdata` (or `cdataSection`).

#### Fast Batch Subcommands (Uniform `===CASE <id> OK|ERR <utf8_byte_len>` Framing)

- `html-cli batch-tree [--script-on] <manifest.tsv>`
  - Manifest lines: `<id>\t<filepath>` (optional 3rd tab column `script-on` / `script-off` to override per-case scripting mode!).
- `html-cli batch-fragment [--script-on] <manifest.tsv>`
  - Manifest lines: `<id>\t<context>\t<filepath>` (optional 4th tab column `script-on` / `script-off`).
- `html-cli batch-tokens <manifest.tsv>`
  - Manifest lines: `<id>\t<filepath>` OR `<id>\t<state>\t<lastStartTag>\t<filepath>` (empty `<lastStartTag>` means `none`).
- `html-cli batch-sanitize [--fragment] <manifest.tsv>`
  - Manifest lines: `<id>\t<filepath>`.

**Stdout framing format:**
```text
===CASE <id> OK <utf8_byte_len>\n
<exact UTF-8 payload bytes>\n
```
or on failure:
```text
===CASE <id> ERR <utf8_byte_len>\n
<exact UTF-8 error message bytes>\n
```
where `<utf8_byte_len>` is `payload.utf8ByteSize`. Batch commands exit `0` after processing all manifest lines.

---

## 8. Verification & Quality Gates

1. **Zero `sorry` / Zero custom axioms / Zero `noncomputable` / Zero external deps.**
2. **Official `html5lib/html5lib-tests` conformance suite:** Measured via `tools/suite_runner.py --engine lean-batch` on:
   - Full `tree-construction/*.dat` (~1,600+ document & fragment tests incl. adoption agency, foster parenting, foreign SVG/MathML, `<template>`, quirks modes),
   - Full `tokenizer/*.test` (6,800+ tokenizer tests incl. named/numeric entities, script/RCDATA/RAWTEXT/bogus comments).
3. **Real-world HTML corpus (`alok/alok.github.io` HTML pages + MathML/SVG blog articles):** 100% exact tree parity vs `parse5` (gold-standard WHATWG HTML5 oracle).
4. **Differential fuzzing, DoS, & OWASP XSS Sanitizer Suite (`tools/diff_fuzz.py`):**
   - 2,000+ grammar-guided & mutated HTML5 documents compared against `parse5` / `html5lib`,
   - DoS attacks (adoption-agency bombs, 10,000 unclosed `<div>`/`<b>` tags, foster-parenting bombs, huge attributes, invalid UTF-8/NUL/surrogates) handled safely in <50ms with zero stack overflow or quadratic hang,
   - 100% of OWASP XSS vectors neutralized by `Html.Sanitize.sanitizeFragment` (verified by re-parsing sanitized HTML through `parse5` and asserting zero `<script>`/`<iframe>`/`<object>`/`on*`/`javascript:`/`vbscript:` survive!).
5. **Lean test driver (`lake test`):** `htmlTest` covering entities, tokenizer states, tree-builder edge cases, `Query`/CSS selectors/`IdAllocator` uniqueness proof, `Rewrite`, `Sanitize`, `Emit` §13.3 + `html5lib` dump, and `Lean.Html` round-trip interop.
