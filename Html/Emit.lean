/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import Html.Error
import Html.Types

namespace Html.Emit

private def asciiLower (s : String) : String :=
  s.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Escape text node content per WHATWG §13.3 (`&`, `\u00A0`, `<`, `>`). -/
def escapeText (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '\u00A0' => acc ++ "&nbsp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | _ => acc.push c
  ) ""

/-- Escape double-quoted attribute value per WHATWG §13.3 (`&`, `\u00A0`, `"`, `<`, `>`). -/
def escapeAttr (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '\u00A0' => acc ++ "&nbsp;"
    | '"' => acc ++ "&quot;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | _ => acc.push c
  ) ""

/-- Whether an HTML tag is a void element per WHATWG §13.1.2 / §13.3. -/
def isVoidElement (tag : String) : Bool :=
  match asciiLower tag with
  | "area" | "base" | "basefont" | "bgsound" | "br" | "col" | "embed" | "frame"
  | "hr" | "img" | "input" | "keygen" | "link" | "meta" | "param" | "source"
  | "track" | "wbr" => true
  | _ => false

/-- Whether an HTML element serializes child text unescaped per WHATWG §13.3. -/
def isRawTextElement (tag : String) : Bool :=
  match asciiLower tag with
  | "style" | "script" | "xmp" | "iframe" | "noembed" | "noframes" | "plaintext" => true
  | _ => false

private def emitAttrs (attrs : Array Attr) : String :=
  attrs.foldl (fun acc a =>
    acc ++ " " ++ a.serializedName ++ "=\"" ++ escapeAttr a.value ++ "\"") ""

private theorem sizeOf_tc_lt (el : Element) (tc : Array Node)
    (h : el.templateContent = some tc) : sizeOf tc < sizeOf el := by
  cases el with
  | mk tag ns attrs children tmpl =>
    simp only at h
    subst h
    simp +arith

private theorem sizeOf_children_lt_el (el : Element) : sizeOf el.children < sizeOf el := by
  cases el
  simp +arith

mutual

private def emitNodesAux (nodes : Array Node) (rawText : Bool) (i : Nat) (acc : String) : String :=
  if h : i < nodes.size then
    emitNodesAux nodes rawText (i + 1) (acc ++ emitNodeAux nodes[i] rawText)
  else acc
termination_by (sizeOf nodes, nodes.size - i)

private def emitNodeAux (n : Node) (rawText : Bool) : String :=
  match n with
  | .text s => if rawText then s else escapeText s
  | .comment s => "<!--" ++ s ++ "-->"
  | .doctype dt => "<!DOCTYPE " ++ dt.name.getD "" ++ ">"
  | .element el =>
    have _ := sizeOf_children_lt_el el
    let startTag := "<" ++ el.tag ++ emitAttrs el.attrs ++ ">"
    if el.ns == .html && isVoidElement el.tag then
      startTag
    else if el.ns == .html && asciiLower el.tag == "template" then
      let inner := match hTc : el.templateContent with
        | some tc =>
          have _ := sizeOf_tc_lt el tc hTc
          emitNodesAux tc false 0 ""
        | none => emitNodesAux el.children false 0 ""
      startTag ++ inner ++ "</" ++ el.tag ++ ">"
    else
      let childRaw := el.ns == .html && isRawTextElement el.tag
      let inner := emitNodesAux el.children childRaw 0 ""
      startTag ++ inner ++ "</" ++ el.tag ++ ">"
termination_by (sizeOf n, 0)

end

/-- Serialize a single `Node` per WHATWG §13.3 HTML5 serialization rules. -/
def emitNode (n : Node) : String :=
  emitNodeAux n false

/-- Serialize a fragment `Array Node` per WHATWG §13.3. -/
def emitNodes (nodes : Array Node) : String :=
  emitNodesAux nodes false 0 ""

/-- Serialize a full `Document` per WHATWG §13.3. -/
def emitDocument (doc : Document) : String :=
  emitNodes doc.children

/-! ### Exact `html5lib-tests` Tree Dump Formatter (Parity with `parse5` & `tools/oracle.py`) -/

private def indentStr (depth : Nat) : String :=
  "| " ++ String.ofList (List.replicate (2 * depth) ' ')

private def formatHtml5libTag (el : Element) : String :=
  match el.ns with
  | .svg => "svg " ++ el.tag
  | .mathml => "math " ++ el.tag
  | .html => el.tag

private def formatDocTypeDump (dt : DocType) : String :=
  let name := dt.name.getD ""
  let pub := dt.publicId.getD ""
  let sys := dt.systemId.getD ""
  if !pub.isEmpty || !sys.isEmpty then
    s!"<!DOCTYPE {name} \"{pub}\" \"{sys}\">"
  else
    s!"<!DOCTYPE {name}>"

mutual

private def dumpNodes (nodes : Array Node) (depth i : Nat) (acc : Array String) : Array String :=
  if h : i < nodes.size then
    let acc' := dumpNode nodes[i] depth acc
    dumpNodes nodes depth (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

private def dumpNode (n : Node) (depth : Nat) (acc : Array String) : Array String :=
  let ind := indentStr depth
  match n with
  | .doctype dt => acc.push (ind ++ formatDocTypeDump dt)
  | .comment data => acc.push (ind ++ "<!-- " ++ data ++ " -->")
  | .text content => acc.push (ind ++ "\"" ++ content ++ "\"")
  | .element el =>
    have _ := sizeOf_children_lt_el el
    let acc1 := acc.push (ind ++ "<" ++ formatHtml5libTag el ++ ">")
    let attrInd := indentStr (depth + 1)
    let sortedAttrs :=
      (el.attrs.map fun a => (a.html5libKey, a.value)).qsort fun x y => x.1 < y.1
    let acc2 := sortedAttrs.foldl (fun a (k, v) =>
      a.push (attrInd ++ k ++ "=\"" ++ v ++ "\"")) acc1
    let acc3 :=
      if el.ns == .html && el.tag == "template" then
        let a' := acc2.push (attrInd ++ "content")
        match hTc : el.templateContent with
        | some tc =>
          have _ := sizeOf_tc_lt el tc hTc
          dumpNodes tc (depth + 2) 0 a'
        | none => a'
      else
        acc2
    dumpNodes el.children (depth + 1) 0 acc3
termination_by (sizeOf n, 0)

end

/-- Render a parsed `Document` in exact `html5lib-tests` tree-dump format. -/
def renderHtml5libDocument (doc : Document) : String :=
  let lines := dumpNodes doc.children 0 0 #[]
  String.intercalate "\n" lines.toList

/-- Render a parsed HTML fragment in exact `html5lib-tests` tree-dump format. -/
def renderHtml5libFragment (nodes : Array Node) : String :=
  let lines := dumpNodes nodes 0 0 #[]
  String.intercalate "\n" lines.toList

/-! ### Exact `html5lib-tests/tokenizer/*.test` JSON Formatter -/

private def attrsToFirstWinsJson (attrs : Array Attr) : Lean.Json :=
  let (pairs, _) := attrs.foldl (fun (acc, seen) a =>
    if seen.contains a.name then (acc, seen)
    else ((a.name, Lean.Json.str a.value) :: acc, seen.push a.name)
  ) ([], (#[] : Array String))
  Lean.Json.mkObj pairs.reverse

/-- Render tokenizer output as `html5lib-tests/tokenizer/*.test` JSON array string,
    coalescing adjacent `.character` tokens into `["Character", "..."]`. -/
def renderHtml5libTokensJson (tokens : Array Token) : String :=
  let flushChars (buf : String) (out : Array Lean.Json) : String × Array Lean.Json :=
    if buf.isEmpty then ("", out)
    else ("", out.push (Lean.Json.arr #[.str "Character", .str buf]))
  let (remBuf, out0) := tokens.foldl (fun (charBuf, out) tok =>
    match tok with
    | .character c => (charBuf.push c, out)
    | .eof => flushChars charBuf out
    | .comment data =>
      let (b, o) := flushChars charBuf out
      (b, o.push (Lean.Json.arr #[.str "Comment", .str data]))
    | .endTag name =>
      let (b, o) := flushChars charBuf out
      (b, o.push (Lean.Json.arr #[.str "EndTag", .str name]))
    | .startTag name attrs selfClosing =>
      let (b, o) := flushChars charBuf out
      let attrJson := attrsToFirstWinsJson attrs
      let arr :=
        if selfClosing then
          #[Lean.Json.str "StartTag", .str name, attrJson, .bool true]
        else
          #[Lean.Json.str "StartTag", .str name, attrJson]
      (b, o.push (Lean.Json.arr arr))
    | .doctype dt =>
      let (b, o) := flushChars charBuf out
      let optStr : Option String → Lean.Json
        | some s => .str s
        | none => .null
      let arr := #[
        Lean.Json.str "DOCTYPE",
        optStr dt.name,
        optStr dt.publicId,
        optStr dt.systemId,
        .bool (!dt.forceQuirks)
      ]
      (b, o.push (Lean.Json.arr arr))
  ) ("", #[])
  let (_, finalOut) := flushChars remBuf out0
  (Lean.Json.arr finalOut).compress

/-! ### Zero-Dependency Bidirectional `Lean.Html` (`Lean.Data.Html`) Interop -/

mutual

private def nodesToLeanHtmlArr (nodes : Array Node) (i : Nat) (acc : Array Lean.Html) :
    Array Lean.Html :=
  if h : i < nodes.size then
    nodesToLeanHtmlArr nodes (i + 1) (acc.push (nodeToLeanHtml nodes[i]))
  else acc
termination_by (sizeOf nodes, nodes.size - i)

/-- Convert an `Html.Node` into Lean core's `Lean.Html`. -/
def nodeToLeanHtml : Node → Lean.Html
  | .text s => .text s
  | .comment s => .raw ("<!--" ++ s ++ "-->")
  | .doctype dt => .raw ("<!DOCTYPE " ++ dt.name.getD "" ++ ">")
  | .element el =>
    have _ := sizeOf_children_lt_el el
    let attrs := el.attrs.map fun a => (a.serializedName, a.value)
    let kids :=
      if el.ns == .html && asciiLower el.tag == "template" then
        match hTc : el.templateContent with
        | some tc =>
          have _ := sizeOf_tc_lt el tc hTc
          nodesToLeanHtmlArr tc 0 (Array.mkEmpty tc.size)
        | none => nodesToLeanHtmlArr el.children 0 (Array.mkEmpty el.children.size)
      else
        nodesToLeanHtmlArr el.children 0 (Array.mkEmpty el.children.size)
    let body := match kids.size with
      | 1 => kids[0]!
      | _ => .seq kids
    .element el.tag attrs body
termination_by n => (sizeOf n, 0)

end

/-- Convert an `Array Html.Node` into `Lean.Html`. -/
def nodesToLeanHtml (nodes : Array Node) : Lean.Html :=
  if nodes.size == 1 then
    nodeToLeanHtml nodes[0]!
  else
    .seq (nodesToLeanHtmlArr nodes 0 (Array.mkEmpty nodes.size))

/-- Convert an `Html.Document` into `Lean.Html`. -/
def documentToLeanHtml (doc : Document) : Lean.Html :=
  nodesToLeanHtml doc.children

private def parseAttrFromLean (k v : String) : Attr :=
  if k == "xmlns" then
    { name := "xmlns", value := v, ns := some "xmlns" }
  else if k.startsWith "xlink:" then
    { name := (k.drop 6).copy, value := v, ns := some "xlink" }
  else if k.startsWith "xml:" then
    { name := (k.drop 4).copy, value := v, ns := some "xml" }
  else if k.startsWith "xmlns:" then
    { name := (k.drop 6).copy, value := v, ns := some "xmlns" }
  else
    { name := k, value := v, ns := none }

private def isMathHtmlIntegrationPoint (tag : String) (attrs : Array (String × String)) : Bool :=
  tag == "annotation-xml" &&
  attrs.any fun (k, v) =>
    asciiLower k == "encoding" &&
    let lv := asciiLower v.trimAscii.copy
    lv == "text/html" || lv == "application/xhtml+xml"

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

mutual

private def ofLeanHtmlArr (parentNs : Namespace) (xs : Array Lean.Html) (i : Nat)
    (acc : Array Node) : Array Node :=
  if h : i < xs.size then
    ofLeanHtmlArr parentNs xs (i + 1) (acc ++ ofLeanHtmlAux parentNs xs[i])
  else acc
termination_by (sizeOf xs, xs.size - i)

private def ofLeanHtmlAux (parentNs : Namespace) : Lean.Html → Array Node
  | .text s => #[.text s]
  | .raw s =>
    if s.startsWith "<!--" && s.endsWith "-->" && s.length >= 7 then
      let inner := ((s.drop 4).dropEnd 3).copy
      if !hasSubstr inner "-->" then #[.comment inner] else #[.text s]
    else if s.startsWith "<!DOCTYPE " && s.endsWith ">" && s.length >= 11 then
      let inner := ((s.drop 10).dropEnd 1).copy
      if !inner.contains '>' then
        let name := inner.trimAscii.copy
        #[.doctype { name := if name.isEmpty then none else some name }]
      else
        #[.text s]
    else
      #[.text s]
  | .seq xs => ofLeanHtmlArr parentNs xs 0 #[]
  | .element tag attrs body =>
    let ns :=
      if tag == "svg" then Namespace.svg
      else if tag == "math" then Namespace.mathml
      else parentNs
    let childNs :=
      if ns == .svg && (tag == "foreignObject" || tag == "desc" || tag == "title") then
        Namespace.html
      else if ns == .mathml && isMathHtmlIntegrationPoint tag attrs then
        Namespace.html
      else
        ns
    let htmlAttrs := attrs.map fun (k, v) =>
      if ns == .html then { name := k, value := v, ns := none : Attr }
      else parseAttrFromLean k v
    let kids := ofLeanHtmlAux childNs body
    if ns == .html && asciiLower tag == "template" then
      #[.element { tag, ns, attrs := htmlAttrs, children := #[], templateContent := some kids }]
    else
      #[.element { tag, ns, attrs := htmlAttrs, children := kids }]
termination_by h => (sizeOf h, 0)

end

/-- Convert Lean core's `Lean.Html` into `Array Html.Node`, preserving SVG/MathML namespaces,
    HTML integration points (`foreignObject`/`desc`/`title`/`annotation-xml`), and foreign attributes. -/
def ofLeanHtml (h : Lean.Html) : Array Node :=
  ofLeanHtmlAux .html h

end Html.Emit
