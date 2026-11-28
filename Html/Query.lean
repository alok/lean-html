/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types

namespace Html

/-! ### Fluent DOM Builders -/

/-- Construct an HTML/SVG/MathML element node. -/
def elem (tag : String) (attrs : Array Attr := #[]) (children : Array Node := #[])
    (ns : Namespace := .html) : Node :=
  .element { tag, ns, attrs, children }

/-- Construct a text node. -/
def text (content : String) : Node :=
  .text content

/-- Construct a comment node. -/
def comment (content : String) : Node :=
  .comment content

/-- Construct an attribute. -/
def attr (name value : String) (ns : Option String := none) : Attr :=
  { name, value, ns }

/-! ### Query Result Types & CSS Selector AST -/

structure ExtractedLink where
  tag : String
  attr : String
  url : String
  text : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

structure HeadingEntry where
  level : Nat
  id? : Option String
  text : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Simple CSS-like selector atom: `*`, `tag`, `#id`, `.class`, `[attr]`, `[attr=val]`. -/
inductive SimpleSelector where
  | any
  | tag (name : String)
  | id (value : String)
  | cls (name : String)
  | hasAttr (name : String)
  | attrEq (name value : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ### Element Accessors & Text Extraction -/

private def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0C'

private def splitAsciiWs (s : String) : Array String :=
  let rec go (cs : List Char) (cur : List Char) (acc : Array String) : Array String :=
    match cs with
    | [] =>
      if cur.isEmpty then acc else acc.push (String.ofList cur.reverse)
    | c :: rest =>
      if isAsciiWs c then
        if cur.isEmpty then go rest [] acc
        else go rest [] (acc.push (String.ofList cur.reverse))
      else
        go rest (c :: cur) acc
  go s.toList [] #[]

private def asciiLower (s : String) : String :=
  s.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def attrMatchesName (a : Attr) (targetLower : String) : Bool :=
  if targetLower.contains ':' then
    asciiLower a.serializedName == targetLower
  else
    a.ns.isNone && asciiLower a.name == targetLower

theorem sizeOf_element_lt (nodes : Array Node) (i : Nat) (h : i < nodes.size)
    (el : Element) (heq : nodes[i] = .element el) : sizeOf el < sizeOf nodes := by
  have h1 := Array.sizeOf_getElem nodes i h
  rw [heq] at h1
  simp only [Node.element.sizeOf_spec] at h1
  omega

theorem sizeOf_children_lt (nodes : Array Node) (i : Nat) (h : i < nodes.size)
    (el : Element) (heq : nodes[i] = .element el) : sizeOf el.children < sizeOf nodes := by
  have h1 := sizeOf_element_lt nodes i h el heq
  cases el with
  | mk _ _ _ _ _ =>
    dsimp only
    simp only [Element.mk.sizeOf_spec] at h1
    omega

theorem sizeOf_templateContent_lt (nodes : Array Node) (i : Nat) (h : i < nodes.size)
    (el : Element) (heq : nodes[i] = .element el) (tc : Array Node)
    (htc : el.templateContent = some tc) : sizeOf tc < sizeOf nodes := by
  have h1 := sizeOf_element_lt nodes i h el heq
  cases el with
  | mk _ _ _ _ tmpl =>
    simp only at htc
    subst htc
    simp only [Element.mk.sizeOf_spec, Option.some.sizeOf_spec] at h1
    omega

namespace Element

def attr? (el : Element) (name : String) : Option String :=
  let target := asciiLower name
  (el.attrs.find? (attrMatchesName · target)).map (·.value)

def hasAttr (el : Element) (name : String) : Bool :=
  (el.attr? name).isSome

def classes (el : Element) : Array String :=
  match el.attr? "class" with
  | some val => splitAsciiWs val
  | none => #[]

def hasClass (el : Element) (cls : String) : Bool :=
  !cls.isEmpty && (el.classes).contains cls

def setAttr (el : Element) (name value : String) : Element :=
  let target := asciiLower name
  let (updated, found) := el.attrs.foldl (fun (acc, seen) a =>
    if !seen && attrMatchesName a target then
      (acc.push { a with value }, true)
    else
      (acc.push a, seen)
  ) (#[], false)
  let finalAttrs := if found then updated else updated.push { name, value }
  { el with attrs := finalAttrs }

def removeAttr (el : Element) (name : String) : Element :=
  let target := asciiLower name
  { el with attrs := el.attrs.filter fun a => !attrMatchesName a target }

def addClass (el : Element) (cls : String) : Element :=
  let trimmed := cls.trimAscii.copy
  if trimmed.isEmpty || el.hasClass trimmed then el
  else
    match el.attr? "class" with
    | none => el.setAttr "class" trimmed
    | some existing =>
      let eTrim := existing.trimAscii.copy
      if eTrim.isEmpty then el.setAttr "class" trimmed
      else el.setAttr "class" (eTrim ++ " " ++ trimmed)

private def textContentNodes (nodes : Array Node) (i : Nat) (acc : String) : String :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .text s => acc ++ s
      | .element child =>
        have _ := sizeOf_children_lt nodes i h child heq
        textContentNodes child.children 0 acc
      | _ => acc
    textContentNodes nodes (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

def textContent (el : Element) : String :=
  textContentNodes el.children 0 ""

end Element

/-! ### DOM Query, CSS Selector Engine, Link & Heading Extraction -/

namespace Query

private def textContentArr (nodes : Array Node) (i : Nat) (acc : String) : String :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .text s => acc ++ s
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        textContentArr el.children 0 acc
      | _ => acc
    textContentArr nodes (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

def textContent (nodes : Array Node) : String :=
  textContentArr nodes 0 ""

private def findAllArr (nodes : Array Node) (pred : Element → Bool) (i : Nat)
    (acc : Array Element) : Array Element :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let acc1 := if pred el then acc.push el else acc
        findAllArr el.children pred 0 acc1
      | _ => acc
    findAllArr nodes pred (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

def findAll (nodes : Array Node) (pred : Element → Bool) : Array Element :=
  findAllArr nodes pred 0 #[]

private def findFirstArr (nodes : Array Node) (pred : Element → Bool) (i : Nat) :
    Option Element :=
  if h : i < nodes.size then
    match heq : nodes[i] with
    | .element el =>
      if pred el then some el
      else
        have _ := sizeOf_children_lt nodes i h el heq
        match findFirstArr el.children pred 0 with
        | some found => some found
        | none => findFirstArr nodes pred (i + 1)
    | _ => findFirstArr nodes pred (i + 1)
  else none
termination_by (sizeOf nodes, nodes.size - i)

def findFirst? (nodes : Array Node) (pred : Element → Bool) : Option Element :=
  findFirstArr nodes pred 0

def byTag (nodes : Array Node) (tag : String) : Array Element :=
  let target := asciiLower tag
  findAll nodes fun el => asciiLower el.tag == target

def byId? (nodes : Array Node) (id : String) : Option Element :=
  findFirst? nodes fun el => el.attr? "id" == some id

def byClass (nodes : Array Node) (cls : String) : Array Element :=
  findAll nodes fun el => el.hasClass cls

/-! #### CSS Selector Parser & Matcher -/

private inductive Combinator where
  | descendant
  | child
  deriving Repr, BEq

private abbrev CompoundSelector := Array SimpleSelector

/-- Complex selector stored right-to-left: `leaf` matches the candidate element,
    and `steps` match ancestors outward. -/
private structure ComplexSelector where
  leaf : CompoundSelector
  steps : List (Combinator × CompoundSelector)
  deriving Repr, BEq

private def isIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
  c == '-' || c == '_' || c == ':' || c.toNat >= 0x80

private def skipWs (cs : List Char) : List Char :=
  cs.dropWhile isAsciiWs

private def takeIdent (cs : List Char) : String × List Char :=
  let rec go : List Char → List Char → String × List Char
    | c :: rest, acc =>
      if isIdentChar c then go rest (c :: acc)
      else (String.ofList acc.reverse, c :: rest)
    | [], acc => (String.ofList acc.reverse, [])
  go cs []

private def parseAttrSelector (cs : List Char) : Except HtmlError (SimpleSelector × List Char) := do
  let cs1 := skipWs cs
  let (name, cs2) := takeIdent cs1
  if name.isEmpty then
    throw (HtmlError.mkAt .decode {} "expected attribute name inside '[...]'")
  let cs3 := skipWs cs2
  match cs3 with
  | ']' :: rest => return (.hasAttr name, rest)
  | '=' :: rest =>
    let cs4 := skipWs rest
    let (val, cs5) ←
      match cs4 with
      | '"' :: qrest =>
        let rec readQ : List Char → List Char → Except HtmlError (String × List Char)
          | '\\' :: c :: tl, acc => readQ tl (c :: acc)
          | '"' :: tl, acc => .ok (String.ofList acc.reverse, tl)
          | c :: tl, acc => readQ tl (c :: acc)
          | [], _ => .error (HtmlError.mkAt .decode {} "unterminated '\"' in attribute selector")
        readQ qrest []
      | '\'' :: qrest =>
        let rec readSQ : List Char → List Char → Except HtmlError (String × List Char)
          | '\\' :: c :: tl, acc => readSQ tl (c :: acc)
          | '\'' :: tl, acc => .ok (String.ofList acc.reverse, tl)
          | c :: tl, acc => readSQ tl (c :: acc)
          | [], _ => .error (HtmlError.mkAt .decode {} "unterminated ''' in attribute selector")
        readSQ qrest []
      | _ =>
        let rec readBare : List Char → List Char → String × List Char
          | c :: tl, acc =>
            if c == ']' || isAsciiWs c then (String.ofList acc.reverse, c :: tl)
            else readBare tl (c :: acc)
          | [], acc => (String.ofList acc.reverse, [])
        let (bareVal, afterBare) := readBare cs4 []
        if bareVal.isEmpty then
          .error (HtmlError.mkAt .decode {} "expected attribute value after '='")
        else
          .ok (bareVal, afterBare)
    match skipWs cs5 with
    | ']' :: after => return (.attrEq name val, after)
    | _ => throw (HtmlError.mkAt .decode {} "expected ']' closing attribute selector")
  | _ => throw (HtmlError.mkAt .decode {} "expected '=' or ']' in attribute selector")

private def parseCompound (cs : List Char) (fuel : Nat) :
    Except HtmlError (CompoundSelector × List Char) :=
  let rec go (rem : List Char) (acc : Array SimpleSelector) (f : Nat) :
      Except HtmlError (CompoundSelector × List Char) :=
    match f with
    | 0 => .error (HtmlError.mkAt .decode {} "selector too complex")
    | f' + 1 =>
      match rem with
      | '*' :: rest =>
        if acc.isEmpty then go rest (acc.push .any) f'
        else .error (HtmlError.mkAt .decode {} "unexpected '*' in compound selector")
      | '#' :: rest => do
        let (idVal, after) := takeIdent rest
        if idVal.isEmpty then
          throw (HtmlError.mkAt .decode {} "expected identifier after '#'")
        go after (acc.push (.id idVal)) f'
      | '.' :: rest => do
        let (clsVal, after) := takeIdent rest
        if clsVal.isEmpty then
          throw (HtmlError.mkAt .decode {} "expected identifier after '.'")
        go after (acc.push (.cls clsVal)) f'
      | '[' :: rest => do
        let (sel, after) ← parseAttrSelector rest
        go after (acc.push sel) f'
      | c :: _ =>
        if acc.isEmpty && isIdentChar c then
          let (tagName, after) := takeIdent rem
          go after (acc.push (.tag tagName)) f'
        else if acc.isEmpty then
          .error (HtmlError.mkAt .decode {} s!"unexpected character '{c}' in CSS selector")
        else
          .ok (acc, rem)
      | [] =>
        if acc.isEmpty then
          .error (HtmlError.mkAt .decode {} "empty CSS selector")
        else
          .ok (acc, [])
  go cs #[] fuel

private def parseComplex (cs : List Char) (fuel : Nat) :
    Except HtmlError (ComplexSelector × List Char) := do
  let cs0 := skipWs cs
  let (first, rem0) ← parseCompound cs0 fuel
  let rec go (cur : ComplexSelector) (rem : List Char) (f : Nat) :
      Except HtmlError (ComplexSelector × List Char) :=
    match f with
    | 0 => .error (HtmlError.mkAt .decode {} "selector too complex")
    | f' + 1 =>
      let hadWs := match rem with | c :: _ => isAsciiWs c | [] => false
      let remWs := skipWs rem
      match remWs with
      | [] => .ok (cur, [])
      | ',' :: _ => .ok (cur, remWs)
      | '>' :: afterGt => do
        let (nextComp, afterComp) ← parseCompound (skipWs afterGt) f'
        let nextCur : ComplexSelector :=
          { leaf := nextComp, steps := (.child, cur.leaf) :: cur.steps }
        go nextCur afterComp f'
      | _ =>
        if hadWs then do
          let (nextComp, afterComp) ← parseCompound remWs f'
          let nextCur : ComplexSelector :=
            { leaf := nextComp, steps := (.descendant, cur.leaf) :: cur.steps }
          go nextCur afterComp f'
        else
          .error (HtmlError.mkAt .decode {} "unexpected token in CSS selector")
  go { leaf := first, steps := [] } rem0 fuel

private def parseSelectorList (input : String) : Except HtmlError (Array ComplexSelector) := do
  let chars := skipWs input.toList
  if chars.isEmpty then
    throw (HtmlError.mkAt .decode {} "empty CSS selector")
  let fuel := chars.length + 16
  let rec go (rem : List Char) (acc : Array ComplexSelector) (f : Nat) :
      Except HtmlError (Array ComplexSelector) :=
    match f with
    | 0 => .error (HtmlError.mkAt .decode {} "selector list too long")
    | f' + 1 => do
      let (sel, after) ← parseComplex rem f'
      let acc' := acc.push sel
      match skipWs after with
      | [] => return acc'
      | ',' :: tail => go tail acc' f'
      | c :: _ => throw (HtmlError.mkAt .decode {} s!"unexpected character '{c}' in selector list")
  go chars #[] fuel

private def matchesSimple (el : Element) : SimpleSelector → Bool
  | .any => true
  | .tag name => asciiLower el.tag == asciiLower name
  | .id val => el.attr? "id" == some val
  | .cls name => el.hasClass name
  | .hasAttr name => el.hasAttr name
  | .attrEq name val => el.attr? name == some val

private def matchesCompound (el : Element) (comp : CompoundSelector) : Bool :=
  comp.all (matchesSimple el)

private def matchesSteps : List (Combinator × CompoundSelector) → List Element → Bool
  | [], _ => true
  | (.child, comp) :: rest, parent :: anc =>
    matchesCompound parent comp && matchesSteps rest anc
  | (.child, _) :: _, [] => false
  | (.descendant, comp) :: rest, ancestors =>
    let rec tryAnc : List Element → Bool
      | [] => false
      | a :: tl =>
        (matchesCompound a comp && matchesSteps rest tl) || tryAnc tl
    tryAnc ancestors

private def matchesComplex (el : Element) (ancestors : List Element) (sel : ComplexSelector) : Bool :=
  matchesCompound el sel.leaf && matchesSteps sel.steps ancestors

private def selectArr (nodes : Array Node) (selectors : Array ComplexSelector)
    (ancestors : List Element) (i : Nat) (acc : Array Element) : Array Element :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let acc1 := if selectors.any (matchesComplex el ancestors) then acc.push el else acc
        selectArr el.children selectors (el :: ancestors) 0 acc1
      | _ => acc
    selectArr nodes selectors ancestors (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

/-- Query using a CSS selector string (supports `*`, `tag`, `#id`, `.class`, `[attr]`,
    `[attr="v"]`, compound selectors, comma lists, descendant space, and `>` child combinators). -/
def select (nodes : Array Node) (selector : String) : Except HtmlError (Array Element) := do
  let sels ← parseSelectorList selector
  return selectArr nodes sels [] 0 #[]

/-! #### Link & Heading Extraction -/

/-- Parse an HTML `srcset` attribute per WHATWG §4.8.4.2.1, returning `(url, descriptor)` pairs.
    Preserves commas embedded inside URLs (such as Cloudinary CDN transforms and `data:` URIs). -/
def parseSrcsetCandidates (srcset : String) : Array (String × String) :=
  let rec skipLead : List Char → List Char
    | c :: rest => if isAsciiWs c || c == ',' then skipLead rest else c :: rest
    | [] => []
  let rec takeUrl : List Char → List Char → List Char × List Char
    | c :: rest, acc =>
      if isAsciiWs c then (acc.reverse, c :: rest)
      else takeUrl rest (c :: acc)
    | [], acc => (acc.reverse, [])
  let rec stripTrailingCommas (rev : List Char) : List Char × Bool :=
    match rev with
    | ',' :: rest =>
      let (stripped, _) := stripTrailingCommas rest
      (stripped, true)
    | other => (other, false)
  let rec takeDescriptor : List Char → Bool → List Char → String × List Char
    | [], _, acc => ((String.ofList acc.reverse).trimAscii.copy, [])
    | c :: rest, inParens, acc =>
      if !inParens && c == ',' then
        ((String.ofList acc.reverse).trimAscii.copy, rest)
      else if c == '(' then
        takeDescriptor rest true (c :: acc)
      else if c == ')' then
        takeDescriptor rest false (c :: acc)
      else
        takeDescriptor rest inParens (c :: acc)
  let rec loop (cs : List Char) (acc : Array (String × String)) (fuel : Nat) :
      Array (String × String) :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match skipLead cs with
      | [] => acc
      | cs1 =>
        let (urlChars, afterUrl) := takeUrl cs1 []
        let (cleanRev, hadTrailingComma) := stripTrailingCommas urlChars.reverse
        let url := String.ofList cleanRev.reverse
        if hadTrailingComma then
          let acc' := if url.isEmpty then acc else acc.push (url, "")
          loop afterUrl acc' fuel'
        else
          let (desc, nextCs) := takeDescriptor afterUrl false []
          let acc' := if url.isEmpty then acc else acc.push (url, desc)
          loop nextCs acc' fuel'
  let chars := srcset.toList
  loop chars #[] (chars.length + 1)

private def parseSrcsetUrls (srcset : String) : Array String :=
  (parseSrcsetCandidates srcset).map (·.1)

private def extractLinksFromElem (el : Element) (acc : Array ExtractedLink) :
    Array ExtractedLink :=
  let tag := asciiLower el.tag
  if tag == "a" then
    match el.attr? "href" with
    | some url =>
      acc.push { tag := "a", attr := "href", url, text := el.textContent.trimAscii.copy }
    | none => acc
  else if tag == "area" then
    match el.attr? "href" with
    | some url =>
      acc.push { tag := "area", attr := "href", url, text := (el.attr? "alt").getD "" }
    | none => acc
  else if tag == "img" then
    let alt := (el.attr? "alt").getD ""
    let acc1 := match el.attr? "src" with
      | some url => acc.push { tag := "img", attr := "src", url, text := alt }
      | none => acc
    match el.attr? "srcset" with
    | some ss =>
      (parseSrcsetUrls ss).foldl (fun a u =>
        a.push { tag := "img", attr := "srcset", url := u, text := alt }) acc1
    | none => acc1
  else if tag == "link" then
    match el.attr? "href" with
    | some url => acc.push { tag := "link", attr := "href", url, text := "" }
    | none => acc
  else if tag == "script" then
    match el.attr? "src" with
    | some url => acc.push { tag := "script", attr := "src", url, text := "" }
    | none => acc
  else if tag == "source" then
    let acc1 := match el.attr? "src" with
      | some url => acc.push { tag := "source", attr := "src", url, text := "" }
      | none => acc
    match el.attr? "srcset" with
    | some ss =>
      (parseSrcsetUrls ss).foldl (fun a u =>
        a.push { tag := "source", attr := "srcset", url := u, text := "" }) acc1
    | none => acc1
  else
    acc

private def extractLinksArr (nodes : Array Node) (i : Nat) (acc : Array ExtractedLink) :
    Array ExtractedLink :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let acc1 := extractLinksFromElem el acc
        extractLinksArr el.children 0 acc1
      | _ => acc
    extractLinksArr nodes (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

def extractLinks (nodes : Array Node) : Array ExtractedLink :=
  extractLinksArr nodes 0 #[]

private def headingLevel? (el : Element) : Option Nat :=
  if el.ns != .html then none
  else
    match asciiLower el.tag with
    | "h1" => some 1
    | "h2" => some 2
    | "h3" => some 3
    | "h4" => some 4
    | "h5" => some 5
    | "h6" => some 6
    | _ => none

private def extractHeadingsArr (nodes : Array Node) (i : Nat) (acc : Array HeadingEntry) :
    Array HeadingEntry :=
  if h : i < nodes.size then
    let acc' := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let acc1 := match headingLevel? el with
          | some lvl =>
            acc.push { level := lvl, id? := el.attr? "id", text := el.textContent.trimAscii.copy }
          | none => acc
        extractHeadingsArr el.children 0 acc1
      | _ => acc
    extractHeadingsArr nodes (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

def extractHeadings (nodes : Array Node) : Array HeadingEntry :=
  extractHeadingsArr nodes 0 #[]

end Query

/-! ### Kernel-Verified Unique HTML `id` Allocator (`IdAllocator`) -/

/-- Kernel-verified unique HTML `id` allocator (inspired by `GwernPort/Html/IdAllocator.lean`).
    Guarantees every allocated ID is unique and avoids any already-taken/reserved IDs. -/
structure IdAllocator where
  taken : List String := []
  deriving Repr, Inhabited

namespace IdAllocator

private def isSlugAlnum (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

/-- Convert heading text into a lowercase URL/HTML-safe slug (falling back to `"section"`). -/
def slugify (text : String) : String :=
  let lower := asciiLower text
  let rec go : List Char → Bool → List Char → List Char
    | [], _, acc =>
      match acc with
      | '-' :: tl => tl.reverse
      | _ => acc.reverse
    | c :: rest, prevDash, acc =>
      if isSlugAlnum c then
        go rest false (c :: acc)
      else if c == ' ' || c == '-' || c == '_' || c == '/' || c == '\t' || c == '\n' then
        if prevDash || acc.isEmpty then go rest true acc
        else go rest true ('-' :: acc)
      else
        go rest prevDash acc
  let result := String.ofList (go lower.toList true [])
  if result.isEmpty then "section" else result

private def decDigit (d : Nat) : Char :=
  Char.ofNat ('0'.toNat + d)

private theorem decDigit_toNat (d : Nat) (hd : d < 10) : (decDigit d).toNat = 48 + d := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | _ + 10 => omega

private def natToDecRev (n : Nat) : List Char :=
  if h : n < 10 then
    [decDigit n]
  else
    decDigit (n % 10) :: natToDecRev (n / 10)
termination_by n

private def parseDecRev : List Char → Nat
  | [] => 0
  | c :: cs => (c.toNat - 48) + 10 * parseDecRev cs

private theorem parseDecRev_natToDecRev (n : Nat) : parseDecRev (natToDecRev n) = n := by
  unfold natToDecRev
  split
  · rename_i h
    simp [parseDecRev, decDigit_toNat n h]
  · rename_i h
    have hlt : n % 10 < 10 := Nat.mod_lt n (by omega)
    have ih := parseDecRev_natToDecRev (n / 10)
    simp [parseDecRev, decDigit_toNat (n % 10) hlt, ih]
    omega
termination_by n

private theorem natToDecRev_inj {m n : Nat} (h : natToDecRev m = natToDecRev n) : m = n := by
  have := congrArg parseDecRev h
  rwa [parseDecRev_natToDecRev, parseDecRev_natToDecRev] at this

private def natToDec (n : Nat) : String :=
  String.ofList (natToDecRev n).reverse

private theorem natToDec_inj {m n : Nat} (h : natToDec m = natToDec n) : m = n := by
  unfold natToDec at h
  have hlist : (natToDecRev m).reverse = (natToDecRev n).reverse := by
    have := congrArg String.toList h
    simpa [String.toList_ofList] using this
  have hrev : natToDecRev m = natToDecRev n := by
    have := congrArg List.reverse hlist
    simpa using this
  exact natToDecRev_inj hrev

/-- Deterministic candidate sequence: `0 ↦ base`, `k + 1 ↦ "{base}-{k + 1}"`. -/
def candidate (base : String) : Nat → String
  | 0 => base
  | k + 1 => base ++ "-" ++ natToDec (k + 1)

private theorem candidate_inj (base : String) {m n : Nat}
    (h : candidate base m = candidate base n) : m = n := by
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ n' =>
      exfalso
      simp only [candidate] at h
      have hlen := congrArg String.toList h
      have hlen2 := congrArg List.length hlen
      simp [String.toList_append] at hlen2
  | succ m' =>
    cases n with
    | zero =>
      exfalso
      simp only [candidate] at h
      have hlen := congrArg String.toList h
      have hlen2 := congrArg List.length hlen
      simp [String.toList_append] at hlen2
    | succ n' =>
      simp only [candidate] at h
      have hlist := congrArg String.toList h
      simp only [String.toList_append, List.append_assoc] at hlist
      have htail := List.append_cancel_left hlist
      have htail2 := List.append_cancel_left htail
      have hdec : natToDec (m' + 1) = natToDec (n' + 1) := by
        have := congrArg String.ofList htail2
        simpa [String.ofList_toList] using this
      have heq := natToDec_inj hdec
      omega

private def firstFreeAux (base : String) (taken : List String) (n : Nat) : Nat → String
  | 0 => candidate base n
  | fuel + 1 =>
    let c := candidate base n
    if c ∈ taken then firstFreeAux base taken (n + 1) fuel else c

/-- Find the first candidate `candidate base k` (`k ≥ start`) not present in `taken`. -/
def firstFree (base : String) (taken : List String) (start : Nat := 0) : String :=
  firstFreeAux base taken start taken.length

private theorem firstFreeAux_not_mem (base : String) (taken : List String) :
    ∀ (fuel : Nat) (rem : List String) (n : Nat),
      rem.length ≤ fuel →
      (∀ k, n ≤ k → candidate base k ∈ taken → candidate base k ∈ rem) →
      firstFreeAux base taken n fuel ∉ taken
  | 0, rem, n, hlen, hsub => by
    intro hmem
    have h1 := hsub n (Nat.le_refl n) hmem
    cases rem with
    | nil => cases h1
    | cons _ _ => simp at hlen
  | fuel + 1, rem, n, hlen, hsub => by
    unfold firstFreeAux
    dsimp only
    split
    · rename_i hmem
      have hrem : candidate base n ∈ rem := hsub n (Nat.le_refl n) hmem
      apply firstFreeAux_not_mem base taken fuel (rem.erase (candidate base n)) (n + 1)
      · have hlenErase := List.length_erase_of_mem hrem
        omega
      · intro k hk hkt
        have hne : candidate base k ≠ candidate base n := fun heq => by
          have := candidate_inj base heq
          omega
        exact (List.mem_erase_of_ne hne).mpr (hsub k (by omega) hkt)
    · rename_i hnotmem
      exact hnotmem

/-- Kernel-verified uniqueness guarantee: `firstFree` NEVER collides with any existing ID in `taken`. -/
theorem firstFree_not_mem (base : String) (taken : List String) (start : Nat) :
    firstFree base taken start ∉ taken :=
  firstFreeAux_not_mem base taken taken.length taken start (Nat.le_refl _) (fun _ _ h => h)

/-- Reserve an explicit already-existing ID in the allocator. -/
def reserve (alloc : IdAllocator) (id : String) : IdAllocator :=
  if id.isEmpty || id ∈ alloc.taken then alloc
  else { taken := id :: alloc.taken }

/-- Allocate a guaranteed-fresh ID derived from `requested` and return the updated allocator. -/
def alloc (a : IdAllocator) (requested : String) : String × IdAllocator :=
  let base := if requested.isEmpty then "section" else requested
  let chosen := firstFree base a.taken 0
  (chosen, { taken := chosen :: a.taken })

theorem alloc_fresh (a : IdAllocator) (requested : String) :
    (a.alloc requested).1 ∉ a.taken := by
  unfold alloc
  exact firstFree_not_mem _ a.taken 0

end IdAllocator

end Html
