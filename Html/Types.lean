/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Lean.Data.Html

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

mutual
  /-- Total structural equality on `Node`. -/
  def Node.beq : Node → Node → Bool
    | .element a, .element b => Element.beq a b
    | .text a, .text b => a == b
    | .comment a, .comment b => a == b
    | .doctype a, .doctype b => a == b
    | _, _ => false

  def Node.beqList : List Node → List Node → Bool
    | [], [] => true
    | x :: xs, y :: ys => Node.beq x y && Node.beqList xs ys
    | _, _ => false

  /-- Total structural equality on `Element`. -/
  def Element.beq : Element → Element → Bool
    | ⟨t1, ns1, a1, c1, tc1⟩, ⟨t2, ns2, a2, c2, tc2⟩ =>
      t1 == t2 &&
      ns1 == ns2 &&
      a1 == a2 &&
      Node.beqList c1.toList c2.toList &&
      match tc1, tc2 with
      | none, none => true
      | some x, some y => Node.beqList x.toList y.toList
      | _, _ => false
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
def parse? (s : String) : Option FragmentContext :=
  let trimmed := s.trimAscii.copy
  if trimmed.isEmpty then
    none
  else
    let parts := (trimmed.splitOn " ").filter (fun (p : String) => !p.isEmpty)
    match parts with
    | [tag] => some { tag, ns := .html }
    | ["svg", tag] => some { tag, ns := .svg }
    | ["math", tag] => some { tag, ns := .mathml }
    | ["html", tag] => some { tag, ns := .html }
    | _ => none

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

/-- Options controlling WHATWG HTML5 parsing. -/
structure ParseOptions where
  /-- Whether `<noscript>` content is parsed as RAWTEXT (scripting enabled) or HTML (scripting off).
      Note: `html5lib-tests` defaults to `scriptingEnabled := false` unless `#script-on` is specified. -/
  scriptingEnabled : Bool := false
  limits : ParseLimits := {}
  deriving Repr, BEq, DecidableEq, Inhabited

end Html
