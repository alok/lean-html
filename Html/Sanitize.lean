/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.TreeBuilder
import Html.Emit

namespace Html

/-- Allowlist policy for defense-in-depth HTML5 XSS sanitization. -/
structure SanitizePolicy where
  /-- Allowed HTML tag names (lowercase). Unlisted tags are unwrapped (or dropped if in `dropSubtreeTags`). -/
  allowedTags : Array String
  /-- Tags whose ENTIRE subtree (including text content) must be dropped. -/
  dropSubtreeTags : Array String
  /-- Global attributes allowed on any allowed element. -/
  globalAttrs : Array String
  /-- Per-tag additional allowed attributes. -/
  tagAttrs : Array (String × Array String)
  /-- Allowed URL schemes for URL attributes (`href`, `src`, `action`, `formaction`, `poster`, `cite`, `data`). -/
  allowedSchemes : Array String := #["http", "https", "mailto"]
  allowRelativeUrls : Bool := true
  allowDataImages : Bool := false
  stripComments : Bool := true
  /-- Automatically enforce `rel="noopener noreferrer"` when `<a target="_blank">` is present. -/
  enforceNoOpener : Bool := true
  /-- Allow `data-*` attributes. -/
  allowDataAttrs : Bool := false
  /-- Allow `aria-*` attributes. -/
  allowAriaAttrs : Bool := true
  deriving Repr, Inhabited

namespace Sanitize

private def asciiLower (s : String) : String :=
  s.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def isAsciiCtrlOrSpace (c : Char) : Bool :=
  c.toNat <= 0x20 || c.toNat == 0x7F

/-- Safe default policy for blog/comment/Markdown HTML (headings, paragraphs, lists, tables,
    links, images, code blocks, blockquotes, inline formatting; blocks all scripts, event handlers,
    dangerous URLs, and foreign-namespace mXSS). -/
def defaultPolicy : SanitizePolicy := {
  allowedTags := #[
    "p", "br", "hr", "div", "span", "wbr",
    "h1", "h2", "h3", "h4", "h5", "h6",
    "strong", "b", "em", "i", "u", "s", "del", "ins", "mark", "small",
    "sub", "sup", "abbr", "cite", "dfn", "kbd", "q", "samp", "var", "time",
    "code", "pre", "blockquote",
    "ul", "ol", "li", "dl", "dt", "dd",
    "a", "img", "figure", "figcaption", "picture",
    "table", "caption", "thead", "tbody", "tfoot", "tr", "th", "td", "colgroup", "col",
    "details", "summary",
    "section", "article", "aside", "header", "footer", "main", "nav", "address"
  ]
  dropSubtreeTags := #[
    "script", "style", "iframe", "object", "embed", "applet",
    "noscript", "template", "textarea", "title", "xmp",
    "noembed", "noframes", "plaintext", "base", "meta", "link",
    "svg", "math"
  ]
  globalAttrs := #["id", "class", "title", "lang", "dir", "role"]
  tagAttrs := #[
    ("a", #["href", "rel", "target", "hreflang"]),
    ("img", #["src", "alt", "width", "height", "loading", "decoding"]),
    ("ol", #["start", "reversed", "type"]),
    ("li", #["value"]),
    ("td", #["colspan", "rowspan", "headers"]),
    ("th", #["colspan", "rowspan", "scope", "headers"]),
    ("col", #["span"]),
    ("colgroup", #["span"]),
    ("q", #["cite"]),
    ("blockquote", #["cite"]),
    ("del", #["cite", "datetime"]),
    ("ins", #["cite", "datetime"]),
    ("time", #["datetime"]),
    ("details", #["open"])
  ]
  allowedSchemes := #["http", "https", "mailto"]
  allowRelativeUrls := true
  allowDataImages := false
  stripComments := true
  enforceNoOpener := true
  allowDataAttrs := false
  allowAriaAttrs := true
}

/-- Strict policy for user-supplied rich text (no images, no tables, minimal inline/block formatting). -/
def strictPolicy : SanitizePolicy := {
  allowedTags := #[
    "p", "br", "strong", "b", "em", "i", "u", "s", "code", "pre",
    "blockquote", "ul", "ol", "li", "a"
  ]
  dropSubtreeTags := defaultPolicy.dropSubtreeTags
  globalAttrs := #["title", "lang", "dir"]
  tagAttrs := #[("a", #["href", "rel"])]
  allowedSchemes := #["http", "https", "mailto"]
  allowRelativeUrls := false
  allowDataImages := false
  stripComments := true
  enforceNoOpener := true
  allowDataAttrs := false
  allowAriaAttrs := false
}

private def isSafeDataImageMime (rest : String) : Bool :=
  rest.startsWith "image/png;" ||
  rest.startsWith "image/jpeg;" ||
  rest.startsWith "image/gif;" ||
  rest.startsWith "image/webp;"

/-- Check whether a URL value is safe under `policy`:
    strips ALL ASCII control characters & whitespace (`0x00..0x20`, `0x7F`) when inspecting
    the scheme so obfuscations like `java\tscript:` or `  \nJaVaScRiPt:` are reliably caught,
    rejecting `javascript:`, `vbscript:`, `data:` (unless `allowDataImages` with safe raster MIME),
    and any scheme not in `policy.allowedSchemes`. -/
def isSafeUrl (policy : SanitizePolicy) (raw : String) : Bool :=
  let noCtrlChars := raw.toList.filter fun c => !isAsciiCtrlOrSpace c
  let cleaned := asciiLower (String.ofList noCtrlChars)
  if cleaned.isEmpty then
    policy.allowRelativeUrls
  else
    -- Find first ':' occurring before any '/', '?', or '#'
    let rec findScheme : List Char → List Char → Option (String × String)
      | [], _ => none
      | ':' :: rest, acc => some (String.ofList acc.reverse, String.ofList rest)
      | c :: rest, acc =>
        if c == '/' || c == '?' || c == '#' then none
        else findScheme rest (c :: acc)
    match findScheme cleaned.toList [] with
    | some (scheme, rest) =>
      if scheme == "javascript" || scheme == "vbscript" then
        false
      else if scheme == "data" then
        policy.allowDataImages && isSafeDataImageMime rest
      else
        policy.allowedSchemes.any fun allowed => asciiLower allowed == scheme
    | none =>
      policy.allowRelativeUrls

private def isUrlAttr (aname : String) : Bool :=
  aname == "href" || aname == "src" || aname == "action" ||
  aname == "formaction" || aname == "poster" || aname == "cite" ||
  aname == "data" || aname == "background"

private def isAttrAllowedForTag (policy : SanitizePolicy) (tagLower attrLower : String) : Bool :=
  if policy.globalAttrs.any (fun g => asciiLower g == attrLower) then
    true
  else if policy.allowAriaAttrs && attrLower.startsWith "aria-" then
    true
  else if policy.allowDataAttrs && attrLower.startsWith "data-" then
    true
  else
    match policy.tagAttrs.find? (fun (t, _) => asciiLower t == tagLower) with
    | some (_, allowed) => allowed.any (fun a => asciiLower a == attrLower)
    | none => false

private def ensureRelTokens (existing : String) : String :=
  let tokens := (existing.splitOn " ").filter fun t => !t.isEmpty
  let hasNoOpener := tokens.any fun t => asciiLower t == "noopener"
  let hasNoReferrer := tokens.any fun t => asciiLower t == "noreferrer"
  let t1 := if hasNoOpener then tokens else tokens ++ ["noopener"]
  let t2 := if hasNoReferrer then t1 else t1 ++ ["noreferrer"]
  String.intercalate " " t2

private def sanitizeAttrs (policy : SanitizePolicy) (tagLower : String) (attrs : Array Attr) :
    Array Attr :=
  let filtered := attrs.foldl (fun acc a =>
    -- Always reject foreign-namespaced attributes (e.g. xlink:href) in HTML
    if a.ns.isSome then acc
    else
      let aname := asciiLower a.name
      -- Hard-block all event handlers (on*) and srcdoc regardless of policy
      if aname.startsWith "on" || aname == "srcdoc" then acc
      else if !isAttrAllowedForTag policy tagLower aname then acc
      else if isUrlAttr aname && !isSafeUrl policy a.value then acc
      else acc.push { name := aname, value := a.value, ns := none }
  ) #[]
  if policy.enforceNoOpener && tagLower == "a" then
    let hasTargetBlank := filtered.any fun a =>
      a.name == "target" && asciiLower a.value.trimAscii.copy == "_blank"
    if hasTargetBlank then
      let (updated, foundRel) := filtered.foldl (fun (acc, found) a =>
        if !found && a.name == "rel" then
          (acc.push { a with value := ensureRelTokens a.value }, true)
        else
          (acc.push a, found)
      ) (#[], false)
      if foundRel then updated
      else updated.push { name := "rel", value := "noopener noreferrer", ns := none }
    else filtered
  else filtered

private theorem sizeOf_children_lt (nodes : Array Node) (i : Nat) (h : i < nodes.size)
    (el : Element) (heq : nodes[i] = .element el) : sizeOf el.children < sizeOf nodes := by
  have h1 := Array.sizeOf_getElem nodes i h
  rw [heq] at h1
  cases el with
  | mk _ _ _ _ _ =>
    dsimp only
    simp only [Node.element.sizeOf_spec, Element.mk.sizeOf_spec] at h1
    omega

private def sanitizeNodesArr (policy : SanitizePolicy) (nodes : Array Node) (i : Nat)
    (acc : Array Node) : Array Node :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .text s => acc.push (.text s)
      | .comment s => if policy.stripComments then acc else acc.push (.comment s)
      | .doctype _ => acc
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        -- Defense-in-depth against foreign-namespace SVG/MathML mXSS: drop non-HTML subtrees
        if el.ns != .html then
          acc
        else
          let tag := asciiLower el.tag
          if policy.dropSubtreeTags.any (fun d => asciiLower d == tag) then
            acc
          else if policy.allowedTags.any (fun a => asciiLower a == tag) then
            let cleanAttrs := sanitizeAttrs policy tag el.attrs
            let cleanChildren := sanitizeNodesArr policy el.children 0 (Array.mkEmpty el.children.size)
            acc.push (.element {
              tag
              ns := .html
              attrs := cleanAttrs
              children := cleanChildren
              templateContent := none
            })
          else
            -- Unlisted non-dangerous tag: unwrap and sanitize children
            sanitizeNodesArr policy el.children 0 acc
    sanitizeNodesArr policy nodes (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

/-- Sanitize a parsed `Array Node` (fragment) under `policy`. -/
def sanitizeNodes (policy : SanitizePolicy := defaultPolicy) (nodes : Array Node) : Array Node :=
  sanitizeNodesArr policy nodes 0 (Array.mkEmpty nodes.size)

private def sanitizeDocShell (policy : SanitizePolicy) (nodes : Array Node) (i : Nat)
    (acc : Array Node) : Array Node :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .doctype dt => acc.push (.doctype dt)
      | .comment s => if policy.stripComments then acc else acc.push (.comment s)
      | .text s => acc.push (.text s)
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        if el.ns == .html && (asciiLower el.tag == "html" || asciiLower el.tag == "body") then
          let kids :=
            if asciiLower el.tag == "html" then
              sanitizeDocShell policy el.children 0 (Array.mkEmpty el.children.size)
            else
              sanitizeNodesArr policy el.children 0 (Array.mkEmpty el.children.size)
          acc.push (.element {
            tag := asciiLower el.tag
            ns := .html
            attrs := sanitizeAttrs policy (asciiLower el.tag) el.attrs
            children := kids
            templateContent := none
          })
        else if el.ns == .html && asciiLower el.tag == "head" then
          -- Strip active/meta head tags; keep an empty clean `<head>` shell
          acc.push (.element { tag := "head", ns := .html, attrs := #[], children := #[] })
        else
          sanitizeNodesArr policy #[.element el] 0 acc
    sanitizeDocShell policy nodes (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

/-- Sanitize a full `Document`, preserving safe `<!DOCTYPE>`/`<html>`/`<head>`/`<body>` structure
    while sanitizing all body content under `policy`. -/
def sanitizeDocument (policy : SanitizePolicy := defaultPolicy) (doc : Document) : Document :=
  { doc with children := sanitizeDocShell policy doc.children 0 (Array.mkEmpty doc.children.size) }

/-- End-to-end convenience: parse HTML fragment, sanitize under `policy`, and serialize safely via WHATWG §13.3. -/
def sanitizeFragment (html : String) (policy : SanitizePolicy := defaultPolicy)
    (opts : ParseOptions := {}) : Except HtmlError String := do
  let nodes ← TreeBuilder.parseFragment html {} opts
  return Emit.emitNodes (sanitizeNodes policy nodes)

/-- ByteArray variant of `sanitizeFragment`. -/
def sanitizeFragmentBytes (bytes : ByteArray) (policy : SanitizePolicy := defaultPolicy)
    (opts : ParseOptions := {}) : Except HtmlError String := do
  let nodes ← TreeBuilder.parseFragmentBytes bytes {} opts
  return Emit.emitNodes (sanitizeNodes policy nodes)

end Sanitize
end Html
