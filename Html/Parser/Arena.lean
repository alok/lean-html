/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.Tokenizer
import Html.Parser.Tables

namespace Html.Parser

open Html.Parser.Tables

/-- Stable integer handle into the flat DOM arena. -/
abbrev NodeId := Nat

/-- Flat arena representation of mutable DOM nodes during WHATWG §13.2.6 tree construction.
    Using integer indices gives O(1) node identity, O(1) parent pointers, O(1) text coalescing,
    and O(1) Perceus in-place reparenting for Foster Parenting and the Adoption Agency Algorithm. -/
inductive ArenaNode where
  | document (children : Array NodeId)
  | doctype (dt : DocType)
  | comment (data : String)
  | text (data : String)
  | element
      (tag : String)
      (ns : Namespace)
      (attrs : Array Attr)
      (children : Array NodeId)
      (templateContent : Option NodeId)
      (parent : Option NodeId)
  deriving Repr, Inhabited

/-- All 23 WHATWG §13.2.6.4 tree-construction insertion modes. -/
inductive InsertionMode where
  | initial
  | beforeHtml
  | beforeHead
  | inHead
  | inHeadNoscript
  | afterHead
  | inBody
  | text
  | inTable
  | inTableText
  | inCaption
  | inColumnGroup
  | inTableBody
  | inRow
  | inCell
  | inSelect
  | inSelectInTable
  | inTemplate
  | afterBody
  | inFrameset
  | afterFrameset
  | afterAfterBody
  | afterAfterFrameset
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Entry in the WHATWG list of active formatting elements. -/
inductive FormattingEntry where
  | marker
  | element (id : NodeId) (tag : String) (attrs : Array Attr)
  deriving Repr, BEq, Inhabited

/-- Complete mutable state of the WHATWG §13.2.6 HTML5 tree builder. -/
structure TBState where
  nodes            : Array ArenaNode := #[.document #[]]
  docId            : NodeId := 0
  quirksMode       : QuirksMode := .noQuirks
  mode             : InsertionMode := .initial
  originalMode     : InsertionMode := .initial
  templateModes    : Array InsertionMode := #[]
  openElements     : Array NodeId := #[]
  activeFormatting : Array FormattingEntry := #[]
  headElement      : Option NodeId := none
  formElement      : Option NodeId := none
  framesetOk       : Bool := true
  fosterParenting  : Bool := false
  pendingTableChars : Array Char := #[]
  ignoreNextLf     : Bool := false
  isFragment       : Bool := false
  fragmentCtx      : Option FragmentContext := none
  fragmentCtxNode  : Option NodeId := none
  scriptingEnabled : Bool := false
  limits           : ParseLimits := {}
  tok              : Tokenizer.State
  deriving Inhabited

namespace TBState

/-- Return `(tag, ns)` if `nid` is an element in the arena. -/
@[inline] def elemInfo? (st : TBState) (nid : NodeId) : Option (String × Namespace) :=
  match st.nodes[nid]? with
  | some (.element tag ns _ _ _ _) => some (tag, ns)
  | _ => none

@[inline] def isHtmlTag (st : TBState) (nid : NodeId) (target : String) : Bool :=
  match st.nodes[nid]? with
  | some (.element tag .html _ _ _ _) => tag == target
  | _ => false

@[inline] def isTagNs (st : TBState) (nid : NodeId) (target : String) (ns : Namespace) : Bool :=
  match st.nodes[nid]? with
  | some (.element tag n _ _ _ _) => tag == target && n == ns
  | _ => false

@[inline] def elemTag (st : TBState) (nid : NodeId) : String :=
  match st.nodes[nid]? with
  | some (.element tag _ _ _ _ _) => tag
  | _ => ""

@[inline] def elemNs (st : TBState) (nid : NodeId) : Namespace :=
  match st.nodes[nid]? with
  | some (.element _ ns _ _ _ _) => ns
  | _ => .html

@[inline] def elemAttrs (st : TBState) (nid : NodeId) : Array Attr :=
  match st.nodes[nid]? with
  | some (.element _ _ attrs _ _ _) => attrs
  | _ => #[]

@[inline] def elemParent? (st : TBState) (nid : NodeId) : Option NodeId :=
  match st.nodes[nid]? with
  | some (.element _ _ _ _ _ p) => p
  | _ => none

@[inline] def elemTemplateContent? (st : TBState) (nid : NodeId) : Option NodeId :=
  match st.nodes[nid]? with
  | some (.element _ _ _ _ tc _) => tc
  | _ => none

@[inline] def currentNode? (st : TBState) : Option NodeId :=
  st.openElements.back?

/-- Adjusted current node per WHATWG §13.2.6.1 (used for foreign-content & CDATA checks). -/
@[inline] def adjustedCurrentNodeInfo? (st : TBState) : Option (String × Namespace × Array Attr) :=
  if st.isFragment && st.openElements.size == 1 then
    match st.fragmentCtxNode with
    | some ctxId =>
      match st.nodes[ctxId]? with
      | some (.element tag ns attrs _ _ _) => some (tag, ns, attrs)
      | _ => none
    | none =>
      match st.fragmentCtx with
      | some fc => some (fc.tag, fc.ns, #[])
      | none => none
  else
    match st.openElements.back? with
    | some nid =>
      match st.nodes[nid]? with
      | some (.element tag ns attrs _ _ _) => some (tag, ns, attrs)
      | _ => none
    | none => none

/-- Whether the tokenizer should treat `<![CDATA[` as a CDATA section (foreign content only). -/
@[inline] def allowCdata (st : TBState) : Bool :=
  match st.adjustedCurrentNodeInfo? with
  | some (_, ns, _) => ns != .html
  | none => false

/-- Check if an element on the stack is an HTML integration point (§13.2.6.5). -/
def isHtmlIntegrationPoint (tag : String) (ns : Namespace) (attrs : Array Attr) : Bool :=
  match ns with
  | .svg => tag == "foreignObject" || tag == "desc" || tag == "title"
  | .mathml =>
    if tag != "annotation-xml" then false
    else Id.run do
      for a in attrs do
        if a.ns.isNone && a.name == "encoding" then
          let v := a.value.toLower
          if v == "text/html" || v == "application/xhtml+xml" then
            return true
      return false
  | .html => false

/-- Check if an element is a MathML text integration point (§13.2.6.5). -/
@[inline] def isMathmlTextIntegrationPoint (tag : String) (ns : Namespace) : Bool :=
  ns == .mathml && (tag == "mi" || tag == "mo" || tag == "mn" || tag == "ms" || tag == "mtext")

/-! ### Arena Allocation & Perceus RC-1 In-Place Mutation -/

/-- Allocate a new node in the arena, enforcing `limits.maxNodes`. -/
def allocNode (st : TBState) (node : ArenaNode) : Except HtmlError (NodeId × TBState) := do
  if st.nodes.size >= st.limits.maxNodes then
    throw (HtmlError.mkAt .limit {} s!"DOM node count exceeds maxNodes ({st.limits.maxNodes})")
  let arr := st.nodes
  let nid := arr.size
  let st' := { st with nodes := #[] }
  return (nid, { st' with nodes := arr.push node })

/-- Update node `nid` in-place (Perceus RC-1 safe). -/
@[inline] def setNode (st : TBState) (nid : NodeId) (node : ArenaNode) : TBState :=
  let arr := st.nodes
  let st' := { st with nodes := #[] }
  { st' with nodes := arr.set! nid node }

/-- Mutate node `nid` strictly in-place by detaching both `st.nodes` AND slot `nid`
    so inner `String` / `Array` fields keep refcount == 1 (zero O(n) copying!). -/
@[noinline] def updateNodeInPlace (st : TBState) (nid : NodeId) (f : ArenaNode → ArenaNode) : TBState :=
  let arr := st.nodes
  let st1 := { st with nodes := #[] }
  if nid >= arr.size then
    { st1 with nodes := arr }
  else
    let cur := arr[nid]!
    let arr1 := arr.set! nid (.comment "")
    let updated := f cur
    { st1 with nodes := arr1.set! nid updated }

/-- Get the actual child-container `NodeId` for a parent node (for HTML `<template>`, its `templateContent` fragment!). -/
@[inline] def containerId (st : TBState) (parentId : NodeId) : NodeId :=
  match st.nodes[parentId]? with
  | some (.element "template" .html _ _ (some tcId) _) => tcId
  | _ => parentId

/-- Get children array of `containerId`. -/
@[inline] def nodeChildren (st : TBState) (nid : NodeId) : Array NodeId :=
  match st.nodes[nid]? with
  | some (.document ch) => ch
  | some (.element _ _ _ ch _ _) => ch
  | _ => #[]

/-- Set parent pointer of `childId` (if it is an element) strictly in-place without closure allocation. -/
@[noinline] def setParentPtr (st : TBState) (childId : NodeId) (newParent : Option NodeId) : TBState :=
  let arr := st.nodes
  let st1 := { st with nodes := #[] }
  if childId >= arr.size then
    { st1 with nodes := arr }
  else
    match arr[childId]! with
    | .element tag ns attrs ch tc _ =>
      let arr1 := arr.set! childId (.comment "")
      { st1 with nodes := arr1.set! childId (.element tag ns attrs ch tc newParent) }
    | _ =>
      { st1 with nodes := arr }

/-- Append `childId` to `targetContainer` strictly in-place (O(1) amortized, refcount == 1, zero closure alloc). -/
@[noinline] def appendChildRaw (st : TBState) (targetContainer childId : NodeId) : TBState :=
  let st1 := st.setParentPtr childId (some targetContainer)
  let arr := st1.nodes
  let st2 := { st1 with nodes := #[] }
  if targetContainer >= arr.size then
    { st2 with nodes := arr }
  else
    let cur := arr[targetContainer]!
    let arr1 := arr.set! targetContainer (.comment "")
    let updated :=
      match cur with
      | .document ch => .document (ch.push childId)
      | .element tag ns attrs ch tc p => .element tag ns attrs (ch.push childId) tc p
      | other => other
    { st2 with nodes := arr1.set! targetContainer updated }

/-- Append a single character to text node `nid` strictly in-place (zero closure alloc, RC == 1). -/
@[noinline] def appendCharToNode (st : TBState) (nid : NodeId) (c : Char) : TBState :=
  let arr := st.nodes
  let st1 := { st with nodes := #[] }
  if nid >= arr.size then
    { st1 with nodes := arr }
  else
    let cur := arr[nid]!
    let arr1 := arr.set! nid (.comment "")
    let updated :=
      match cur with
      | .text s => .text (s.push c)
      | other => other
    { st1 with nodes := arr1.set! nid updated }

/-- Append a string chunk to text node `nid` strictly in-place (zero closure alloc, RC == 1). -/
@[noinline] def appendStrToNode (st : TBState) (nid : NodeId) (chunk : String) : TBState :=
  let arr := st.nodes
  let st1 := { st with nodes := #[] }
  if nid >= arr.size then
    { st1 with nodes := arr }
  else
    let cur := arr[nid]!
    let arr1 := arr.set! nid (.comment "")
    let updated :=
      match cur with
      | .text s => .text (s ++ chunk)
      | other => other
    { st1 with nodes := arr1.set! nid updated }

/-- Insert `childId` inside `targetContainer` immediately BEFORE `refChildId` (or append if not found). -/
def insertBeforeRaw (st : TBState) (targetContainer childId refChildId : NodeId) : TBState :=
  let st1 := st.setParentPtr childId (some targetContainer)
  let insertInArr (ch : Array NodeId) : Array NodeId := Id.run do
    let mut out := Array.mkEmpty (ch.size + 1)
    let mut inserted := false
    for x in ch do
      if !inserted && x == refChildId then
        out := out.push childId
        inserted := true
      out := out.push x
    if !inserted then out := out.push childId
    return out
  st1.updateNodeInPlace targetContainer fun
    | .document ch => .document (insertInArr ch)
    | .element tag ns attrs ch tc p => .element tag ns attrs (insertInArr ch) tc p
    | other => other

/-- Remove `childId` from `parentContainer`'s children array and clear its parent pointer. -/
def removeChildRaw (st : TBState) (parentContainer childId : NodeId) : TBState :=
  let filterOut (ch : Array NodeId) : Array NodeId := Id.run do
    let mut out := Array.mkEmpty ch.size
    for x in ch do
      if x != childId then out := out.push x
    return out
  let st1 := st.updateNodeInPlace parentContainer fun
    | .document ch => .document (filterOut ch)
    | .element tag ns attrs ch tc p => .element tag ns attrs (filterOut ch) tc p
    | other => other
  st1.setParentPtr childId none

/-- Detach `childId` from whatever parent currently holds it. -/
def detachNode (st : TBState) (childId : NodeId) : TBState :=
  match st.elemParent? childId with
  | some p => st.removeChildRaw p childId
  | none => st

/-- Merge attributes from `incoming` into element `nid` without overwriting existing attributes. -/
def mergeMissingAttrs (st : TBState) (nid : NodeId) (incoming : Array Attr) : TBState :=
  let maxAttrs := st.limits.maxAttributesPerElement
  st.updateNodeInPlace nid fun
    | .element tag ns attrs ch tc p =>
      let merged := Id.run do
        let mut out := attrs
        for a in incoming do
          let mut existsAttr := false
          for e in out do
            if e.name == a.name && e.ns == a.ns then
              existsAttr := true
              break
          if !existsAttr && out.size < maxAttrs then
            out := out.push a
        return out
      .element tag ns merged ch tc p
    | other => other

/-! ### Appropriate Place for Inserting a Node & Foster Parenting (§13.2.6.1) -/

/-- Insertion target: `(containerNodeId, optionalInsertBeforeNodeId)`. -/
abbrev InsertTarget := NodeId × Option NodeId

/-- Check if `target` is a foster-parenting container (`table`, `tbody`, `tfoot`, `thead`, `tr`). -/
@[inline] def isFosterTarget (st : TBState) (nid : NodeId) : Bool :=
  match st.nodes[nid]? with
  | some (.element tag .html _ _ _ _) =>
    tag == "table" || tag == "tbody" || tag == "tfoot" || tag == "thead" || tag == "tr"
  | _ => false

/-- Slow path for foster parenting inside `appropriatePlace`. -/
private def appropriatePlaceFoster (st : TBState) : InsertTarget := Id.run do
  -- Find last `template` and last `table` on stack of open elements
  let mut lastTemplateIdx : Option Nat := none
  let mut lastTableIdx : Option Nat := none
  for i in [:st.openElements.size] do
    let nid := st.openElements[i]!
    if st.isHtmlTag nid "template" then lastTemplateIdx := some i
    if st.isHtmlTag nid "table" then lastTableIdx := some i
  match lastTemplateIdx, lastTableIdx with
  | some ti, none =>
    return (st.containerId st.openElements[ti]!, none)
  | some ti, some tabi =>
    if ti > tabi then
      return (st.containerId st.openElements[ti]!, none)
    else
      let tableId := st.openElements[tabi]!
      match st.elemParent? tableId with
      | some p => return (p, some tableId)
      | none =>
        if tabi > 0 then
          return (st.containerId st.openElements[tabi - 1]!, none)
        else
          return (st.containerId st.openElements[0]!, none)
  | none, some tabi =>
    let tableId := st.openElements[tabi]!
    match st.elemParent? tableId with
    | some p => return (p, some tableId)
    | none =>
      if tabi > 0 then
        return (st.containerId st.openElements[tabi - 1]!, none)
      else
        return (st.containerId st.openElements[0]!, none)
  | none, none =>
    return (st.containerId (st.openElements[0]?.getD st.docId), none)

/-- Compute the appropriate place for inserting a node per WHATWG §13.2.6.1 (including Foster Parenting). -/
@[noinline] def appropriatePlace (st : TBState) (overrideTarget : Option NodeId := none) : InsertTarget :=
  let target :=
    match overrideTarget with
    | some t => t
    | none => st.openElements.back?.getD st.docId
  if st.fosterParenting && st.isFosterTarget target then
    st.appropriatePlaceFoster
  else
    (st.containerId target, none)

/-- Insert a node at `InsertTarget`. -/
def insertAtTarget (st : TBState) (tgt : InsertTarget) (childId : NodeId) : TBState :=
  match tgt with
  | (container, none) => st.appendChildRaw container childId
  | (container, some refId) => st.insertBeforeRaw container childId refId

/-- Find the `NodeId` of an immediately preceding text node at `(container, beforeOpt)`, if any.
    Marked `@[noinline]` so LCNF cannot retain a reference to `st.nodes` across subsequent in-place mutation. -/
@[noinline] private def findPrevTextNode? (st : TBState) (container : NodeId) (beforeOpt : Option NodeId) :
    Option NodeId :=
  let ch := st.nodeChildren container
  let prevId? : Option NodeId :=
    match beforeOpt with
    | none => ch.back?
    | some refId => Id.run do
      let mut prev : Option NodeId := none
      for x in ch do
        if x == refId then return prev
        prev := some x
      return ch.back?
  match prevId? with
  | some pid =>
    match st.nodes[pid]? with
    | some (.text _) => some pid
    | _ => none
  | none => none

/-- Insert a character at the appropriate place, coalescing into an immediately preceding text node in O(1)! -/
def insertChar (st : TBState) (c : Char) : Except HtmlError TBState := do
  let (container, beforeOpt) := st.appropriatePlace none
  if container == st.docId then
    return st
  match findPrevTextNode? st container beforeOpt with
  | some pid =>
    return st.appendCharToNode pid c
  | none =>
    let (nid, st1) ← st.allocNode (.text (String.singleton c))
    return st1.insertAtTarget (container, beforeOpt) nid

/-- Insert a non-empty text chunk at the appropriate place, coalescing into an immediately preceding text node. -/
def insertText (st : TBState) (chunk : String) : Except HtmlError TBState := do
  let (container, beforeOpt) := st.appropriatePlace none
  if container == st.docId then
    return st
  match findPrevTextNode? st container beforeOpt with
  | some pid =>
    return st.appendStrToNode pid chunk
  | none =>
    let (nid, st1) ← st.allocNode (.text chunk)
    return st1.insertAtTarget (container, beforeOpt) nid

/-- Insert a comment node (either directly into `overrideTarget` or at the appropriate insertion place). -/
def insertComment (st : TBState) (data : String) (overrideTarget : Option NodeId := none) :
    Except HtmlError TBState := do
  let tgt :=
    match overrideTarget with
    | some t => (t, none)
    | none => st.appropriatePlace none
  let (nid, st1) ← st.allocNode (.comment data)
  return st1.insertAtTarget tgt nid

/-- Create an element (plus a `templateContent` fragment if HTML `<template>`). -/
def createElement (st : TBState) (tag : String) (ns : Namespace) (attrs : Array Attr) :
    Except HtmlError (NodeId × TBState) := do
  if ns == .html && tag == "template" then
    let (fragId, st1) ← st.allocNode (.document #[])
    st1.allocNode (.element tag ns attrs #[] (some fragId) none)
  else
    st.allocNode (.element tag ns attrs #[] none none)

/-- Insert a foreign or HTML element at the appropriate place and push it onto `openElements`.
    Enforces `limits.maxOpenElements`. -/
def insertForeignElement (st : TBState) (tag : String) (ns : Namespace) (attrs : Array Attr)
    (onlyAddToElemStack : Bool := false) : Except HtmlError (NodeId × TBState) := do
  if st.openElements.size >= st.limits.maxOpenElements then
    throw (HtmlError.mkAt .limit {} s!"open elements stack exceeds maxOpenElements ({st.limits.maxOpenElements})")
  let tgt := st.appropriatePlace none
  let (nid, st1) ← st.createElement tag ns attrs
  let st2 := if onlyAddToElemStack then st1 else st1.insertAtTarget tgt nid
  let oe := st2.openElements
  let st3 := { st2 with openElements := #[] }
  return (nid, { st3 with openElements := oe.push nid })

@[inline] def insertHtmlElement (st : TBState) (tag : String) (attrs : Array Attr) :
    Except HtmlError (NodeId × TBState) :=
  st.insertForeignElement tag .html attrs false

/-! ### Stack of Open Elements & Scope Predicates (§13.2.4.2) -/

@[inline] def popOpen (st : TBState) : TBState :=
  let oe := st.openElements
  let st1 := { st with openElements := #[] }
  { st1 with openElements := oe.pop }

def popUntilHtml (st : TBState) (target : String) : TBState := Id.run do
  let mut s := st
  while !s.openElements.isEmpty do
    let top := s.openElements.back!
    s := s.popOpen
    if s.isHtmlTag top target then break
  return s

def popUntilHtmlPred (st : TBState) (pred : String → Bool) : TBState := Id.run do
  let mut s := st
  while !s.openElements.isEmpty do
    let top := s.openElements.back!
    s := s.popOpen
    if s.elemNs top == .html && pred (s.elemTag top) then break
  return s

def removeFromOpenElements (st : TBState) (nid : NodeId) : TBState :=
  let oe := st.openElements
  let st1 := { st with openElements := #[] }
  let out := Id.run do
    let mut a := Array.mkEmpty oe.size
    for x in oe do
      if x != nid then a := a.push x
    return a
  { st1 with openElements := out }

def indexInOpenElements? (st : TBState) (nid : NodeId) : Option Nat := Id.run do
  let mut i := st.openElements.size
  while i > 0 do
    i := i - 1
    if st.openElements[i]! == nid then return some i
  return none

def hasHtmlElementOnStack (st : TBState) (target : String) : Bool := Id.run do
  for nid in st.openElements do
    if st.isHtmlTag nid target then return true
  return false

/-- Generic WHATWG §13.2.4.2 "have a particular element in scope" check. -/
def inScopeWhere (st : TBState) (matchTarget : String → Namespace → Bool)
    (isBarrier : String → Namespace → Bool) : Bool := Id.run do
  let mut i := st.openElements.size
  while i > 0 do
    i := i - 1
    let nid := st.openElements[i]!
    match st.elemInfo? nid with
    | some (tag, ns) =>
      if matchTarget tag ns then return true
      if isBarrier tag ns then return false
    | none => pure ()
  return false

def inScope (st : TBState) (target : String) : Bool :=
  st.inScopeWhere (fun t ns => ns == .html && t == target) isDefaultScopeBarrier

def inScopeId (st : TBState) (targetId : NodeId) : Bool := Id.run do
  let mut i := st.openElements.size
  while i > 0 do
    i := i - 1
    let nid := st.openElements[i]!
    if nid == targetId then return true
    match st.elemInfo? nid with
    | some (tag, ns) =>
      if isDefaultScopeBarrier tag ns then return false
    | none => pure ()
  return false

def inScopePred (st : TBState) (pred : String → Bool) : Bool :=
  st.inScopeWhere (fun t ns => ns == .html && pred t) isDefaultScopeBarrier

def inListItemScope (st : TBState) (target : String) : Bool :=
  st.inScopeWhere (fun t ns => ns == .html && t == target)
    (fun t ns => isDefaultScopeBarrier t ns || (ns == .html && (t == "ol" || t == "ul")))

def inButtonScope (st : TBState) (target : String) : Bool :=
  st.inScopeWhere (fun t ns => ns == .html && t == target)
    (fun t ns => isDefaultScopeBarrier t ns || (ns == .html && t == "button"))

def inTableScope (st : TBState) (target : String) : Bool :=
  st.inScopeWhere (fun t ns => ns == .html && t == target)
    (fun t ns => ns == .html && (t == "html" || t == "table" || t == "template"))

def inTableScopePred (st : TBState) (pred : String → Bool) : Bool :=
  st.inScopeWhere (fun t ns => ns == .html && pred t)
    (fun t ns => ns == .html && (t == "html" || t == "table" || t == "template"))

def inSelectScope (st : TBState) (target : String) : Bool :=
  st.inScopeWhere (fun t ns => ns == .html && t == target)
    (fun t ns => !(ns == .html && (t == "optgroup" || t == "option")))

def clearStackBackToTableContext (st : TBState) : TBState := Id.run do
  let mut s := st
  while !s.openElements.isEmpty do
    let top := s.openElements.back!
    if s.elemNs top == .html &&
       (let t := s.elemTag top; t == "table" || t == "template" || t == "html") then
      break
    s := s.popOpen
  return s

def clearStackBackToTableBodyContext (st : TBState) : TBState := Id.run do
  let mut s := st
  while !s.openElements.isEmpty do
    let top := s.openElements.back!
    if s.elemNs top == .html &&
       (let t := s.elemTag top; t == "tbody" || t == "tfoot" || t == "thead" || t == "template" || t == "html") then
      break
    s := s.popOpen
  return s

def clearStackBackToTableRowContext (st : TBState) : TBState := Id.run do
  let mut s := st
  while !s.openElements.isEmpty do
    let top := s.openElements.back!
    if s.elemNs top == .html &&
       (let t := s.elemTag top; t == "tr" || t == "template" || t == "html") then
      break
    s := s.popOpen
  return s

def generateImpliedEndTags (st : TBState) (exceptTag : Option String := none) : TBState := Id.run do
  let mut s := st
  while !s.openElements.isEmpty do
    let top := s.openElements.back!
    if s.elemNs top == .html then
      let t := s.elemTag top
      if isImpliedEndTag t && exceptTag != some t then
        s := s.popOpen
      else break
    else break
  return s

def generateAllImpliedEndTagsThoroughly (st : TBState) : TBState := Id.run do
  let mut s := st
  while !s.openElements.isEmpty do
    let top := s.openElements.back!
    if s.elemNs top == .html && isThoroughImpliedEndTag (s.elemTag top) then
      s := s.popOpen
    else break
  return s

def closePElement (st : TBState) : TBState :=
  let st1 := st.generateImpliedEndTags (some "p")
  st1.popUntilHtml "p"

/-- Reset the insertion mode appropriately (§13.2.4.1). -/
def resetInsertionMode (st : TBState) : TBState := Id.run do
  let mut last := false
  let mut idx := st.openElements.size
  while idx > 0 do
    idx := idx - 1
    let mut nodeId := st.openElements[idx]!
    if idx == 0 then
      last := true
      if st.isFragment then
        match st.fragmentCtxNode with
        | some ctxId => nodeId := ctxId
        | none => pure ()
    match st.elemInfo? nodeId with
    | some (tag, .html) =>
      if tag == "select" then
        if !last then
          let mut anc := idx
          while anc > 0 do
            anc := anc - 1
            let aId := st.openElements[anc]!
            if st.isHtmlTag aId "template" then break
            if st.isHtmlTag aId "table" then
              return { st with mode := .inSelectInTable }
        return { st with mode := .inSelect }
      else if (tag == "td" || tag == "th") && !last then
        return { st with mode := .inCell }
      else if tag == "tr" then
        return { st with mode := .inRow }
      else if tag == "tbody" || tag == "thead" || tag == "tfoot" then
        return { st with mode := .inTableBody }
      else if tag == "caption" then
        return { st with mode := .inCaption }
      else if tag == "colgroup" then
        return { st with mode := .inColumnGroup }
      else if tag == "table" then
        return { st with mode := .inTable }
      else if tag == "template" then
        return { st with mode := st.templateModes.back?.getD .inBody }
      else if tag == "head" && !last then
        return { st with mode := .inHead }
      else if tag == "body" then
        return { st with mode := .inBody }
      else if tag == "frameset" then
        return { st with mode := .inFrameset }
      else if tag == "html" then
        match st.headElement with
        | none => return { st with mode := .beforeHead }
        | some _ => return { st with mode := .afterHead }
      else if last then
        return { st with mode := .inBody }
    | _ =>
      if last then
        return { st with mode := .inBody }
  return { st with mode := .inBody }

/-! ### Active Formatting Elements & Adoption Agency Algorithm (§13.2.4.3, §13.2.6.4.7) -/

/-- Push a formatting element with the WHATWG Noah's Ark clause (max 3 identical entries since last marker)
    and DoS cap (`limits.maxActiveFormatting`). -/
def pushActiveFormatting (st : TBState) (nid : NodeId) (tag : String) (attrs : Array Attr) :
    Except HtmlError TBState := do
  -- Noah's Ark clause: scan backwards to last marker; if 3 matching (tag, attrs) exist, remove the earliest!
  let mut af := st.activeFormatting
  let mut matchCount : Nat := 0
  let mut earliestMatchIdx : Option Nat := none
  let mut i := af.size
  while i > 0 do
    i := i - 1
    match af[i]! with
    | .marker => break
    | .element _ t a =>
      if t == tag && a == attrs then
        matchCount := matchCount + 1
        earliestMatchIdx := some i
  if matchCount >= 3 then
    if let some remIdx := earliestMatchIdx then
      af := af.eraseIdx! remIdx
  if af.size >= st.limits.maxActiveFormatting then
    throw (HtmlError.mkAt .limit {} s!"active formatting list exceeds maxActiveFormatting ({st.limits.maxActiveFormatting})")
  let st1 := { st with activeFormatting := #[] }
  return { st1 with activeFormatting := af.push (.element nid tag attrs) }

def pushFormattingMarker (st : TBState) : Except HtmlError TBState := do
  if st.activeFormatting.size >= st.limits.maxActiveFormatting then
    throw (HtmlError.mkAt .limit {} s!"active formatting list exceeds maxActiveFormatting ({st.limits.maxActiveFormatting})")
  let af := st.activeFormatting
  let st1 := { st with activeFormatting := #[] }
  return { st1 with activeFormatting := af.push .marker }

def clearActiveFormattingUpToMarker (st : TBState) : TBState := Id.run do
  let mut af := st.activeFormatting
  while !af.isEmpty do
    let top := af.back!
    af := af.pop
    if top == .marker then break
  return { st with activeFormatting := af }

def removeFromActiveFormatting (st : TBState) (nid : NodeId) : TBState :=
  let af := st.activeFormatting
  let st1 := { st with activeFormatting := #[] }
  let out := Id.run do
    let mut a := Array.mkEmpty af.size
    for e in af do
      match e with
      | .element id _ _ => if id != nid then a := a.push e
      | .marker => a := a.push .marker
    return a
  { st1 with activeFormatting := out }

def indexInActiveFormatting? (st : TBState) (nid : NodeId) : Option Nat := Id.run do
  let mut i := st.activeFormatting.size
  while i > 0 do
    i := i - 1
    match st.activeFormatting[i]! with
    | .element id _ _ => if id == nid then return some i
    | .marker => pure ()
  return none

/-- Reconstruct the active formatting elements (§13.2.4.3). -/
def reconstructActiveFormatting (st : TBState) : Except HtmlError TBState := do
  if st.activeFormatting.isEmpty then return st
  let lastIdx := st.activeFormatting.size - 1
  match st.activeFormatting[lastIdx]! with
  | .marker => return st
  | .element lid _ _ =>
    if (st.indexInOpenElements? lid).isSome then return st
  -- Rewind until marker or element on openElements stack
  let mut idx := lastIdx
  while idx > 0 do
    let prev := idx - 1
    match st.activeFormatting[prev]! with
    | .marker => break
    | .element pid _ _ =>
      if (st.indexInOpenElements? pid).isSome then break
    idx := prev
  -- Walk forward recreating each element
  let mut s := st
  while idx < s.activeFormatting.size do
    match s.activeFormatting[idx]! with
    | .element _ tag attrs =>
      let (newId, s1) ← s.insertHtmlElement tag attrs
      let af := s1.activeFormatting
      let s2 := { s1 with activeFormatting := #[] }
      s := { s2 with activeFormatting := af.set! idx (.element newId tag attrs) }
    | .marker => pure ()
    idx := idx + 1
  return s

/-- WHATWG §13.2.6.4.7 Adoption Agency Algorithm (strictly bounded by `maxAdoptionOuter` = 8, `maxAdoptionInner` = 3). -/
def runAdoptionAgency (st : TBState) (subject : String) : Except HtmlError TBState := do
  -- Step 2: current node matches subject and is not in activeFormatting -> just pop!
  match st.currentNode? with
  | some curId =>
    if st.isHtmlTag curId subject && (st.indexInActiveFormatting? curId).isNone then
      return st.popOpen
  | none => return st
  let mut s := st
  let mut outer : Nat := 0
  while outer < s.limits.maxAdoptionOuter do
    outer := outer + 1
    -- Step 5: find last entry in activeFormatting after last marker matching `subject`
    let mut fmtIdx? : Option Nat := none
    let mut fmtId : NodeId := 0
    let mut fmtTag : String := ""
    let mut fmtAttrs : Array Attr := #[]
    let mut fi := s.activeFormatting.size
    while fi > 0 do
      fi := fi - 1
      match s.activeFormatting[fi]! with
      | .marker => break
      | .element eid et ea =>
        if et == subject then
          fmtIdx? := some fi
          fmtId := eid; fmtTag := et; fmtAttrs := ea
          break
    let some fmtIdx := fmtIdx? | do
      -- "any other end tag" fallback: pop until subject if not special
      let mut i := s.openElements.size
      while i > 0 do
        i := i - 1
        let nid := s.openElements[i]!
        if s.isHtmlTag nid subject then
          s := s.generateImpliedEndTags (some subject)
          while !s.openElements.isEmpty do
            let top := s.openElements.back!
            s := s.popOpen
            if top == nid then break
          return s
        else if isSpecialElement (s.elemTag nid) (s.elemNs nid) then
          return s
      return s
    -- Step 6: formatting element not in openElements -> parse error, remove from activeFormatting
    let some fmtOpenIdx := s.indexInOpenElements? fmtId | do
      return s.removeFromActiveFormatting fmtId
    -- Step 7: formatting element in openElements, but not in scope -> ignore
    if !s.inScopeId fmtId then
      return s
    -- Step 9: find furthest block (first special element strictly below fmtOpenIdx in openElements)
    let mut fbOpenIdx? : Option Nat := none
    let mut k := fmtOpenIdx + 1
    while k < s.openElements.size do
      let nid := s.openElements[k]!
      if isSpecialElement (s.elemTag nid) (s.elemNs nid) then
        fbOpenIdx? := some k
        break
      k := k + 1
    let some fbOpenIdx := fbOpenIdx? | do
      -- Step 10: no furthest block -> pop up to and including formatting element, remove from activeFormatting
      while !s.openElements.isEmpty do
        let top := s.openElements.back!
        s := s.popOpen
        if top == fmtId then break
      return s.removeFromActiveFormatting fmtId
    let fbId := s.openElements[fbOpenIdx]!
    -- Step 11: common ancestor is element immediately above formatting element on openElements
    let commonAncestorId := if fmtOpenIdx > 0 then s.openElements[fmtOpenIdx - 1]! else s.docId
    -- Step 12: bookmark starts at formatting element's position in activeFormatting
    let mut bookmark := fmtIdx
    -- Step 13: inner loop
    let mut nodeOpenIdx := fbOpenIdx
    let mut nodeId := fbId
    let mut lastNodeId := fbId
    let mut inner : Nat := 0
    while true do
      inner := inner + 1
      if nodeOpenIdx == 0 then break
      nodeOpenIdx := nodeOpenIdx - 1
      nodeId := s.openElements[nodeOpenIdx]!
      if nodeId == fmtId then break
      let nodeAfIdx? := s.indexInActiveFormatting? nodeId
      -- Step 13.5: inner > maxAdoptionInner and node is in activeFormatting -> remove from activeFormatting
      if inner > s.limits.maxAdoptionInner then
        if let some afi := nodeAfIdx? then
          s := { s with activeFormatting := s.activeFormatting.eraseIdx! afi }
          if afi < bookmark then bookmark := bookmark - 1
          continue
      let some afi := nodeAfIdx? | do
        -- Step 13.6: node not in activeFormatting -> remove from openElements
        s := { s with openElements := s.openElements.eraseIdx! nodeOpenIdx }
        continue
      -- Step 13.7: create replacement element for node
      let (repTag, repAttrs) :=
        match s.activeFormatting[afi]! with
        | .element _ t a => (t, a)
        | .marker => (s.elemTag nodeId, s.elemAttrs nodeId)
      let (newNodeId, s1) ← s.createElement repTag .html repAttrs
      s := s1
      s := { s with
        activeFormatting := s.activeFormatting.set! afi (.element newNodeId repTag repAttrs)
        openElements := s.openElements.set! nodeOpenIdx newNodeId
      }
      nodeId := newNodeId
      -- Step 13.8: if lastNode is furthest block, move bookmark after node in activeFormatting
      if lastNodeId == fbId then
        bookmark := afi + 1
      -- Step 13.9: detach lastNode from its parent and append to node
      s := s.detachNode lastNodeId
      s := s.appendChildRaw (s.containerId nodeId) lastNodeId
      -- Step 13.10: lastNode := node
      lastNodeId := nodeId
    -- Step 14: insert lastNode at appropriate place using commonAncestor as override target
    let tgt := s.appropriatePlace (some commonAncestorId)
    s := s.detachNode lastNodeId
    s := s.insertAtTarget tgt lastNodeId
    -- Step 15: create new formatting element for subject
    let (newFmtId, s2) ← s.createElement fmtTag .html fmtAttrs
    s := s2
    -- Step 16: move all children of furthest block to newFmtId
    let fbContainer := s.containerId fbId
    let fbChildren := s.nodeChildren fbContainer
    for chId in fbChildren do
      s := s.removeChildRaw fbContainer chId
      s := s.appendChildRaw (s.containerId newFmtId) chId
    -- Step 17: append newFmtId to furthest block
    s := s.appendChildRaw fbContainer newFmtId
    -- Step 18: remove old formatting element from activeFormatting and insert newFmtId at bookmark
    let oldFmtAfIdx? := s.indexInActiveFormatting? fmtId
    if let some oidx := oldFmtAfIdx? then
      s := { s with activeFormatting := s.activeFormatting.eraseIdx! oidx }
      if oidx < bookmark then bookmark := bookmark - 1
    let insIdx := min bookmark s.activeFormatting.size
    let af := s.activeFormatting
    let af' := (af.extract 0 insIdx).push (.element newFmtId fmtTag fmtAttrs) ++ af.extract insIdx af.size
    s := { s with activeFormatting := af' }
    -- Step 19: remove old formatting element from openElements and insert newFmtId right after furthest block
    s := s.removeFromOpenElements fmtId
    match s.indexInOpenElements? fbId with
    | some fbNewIdx =>
      let oe := s.openElements
      let pos := fbNewIdx + 1
      let oe' := (oe.extract 0 pos).push newFmtId ++ oe.extract pos oe.size
      s := { s with openElements := oe' }
    | none => pure ()
  return s

/-! ### Freezing Arena into Immutable `Html.Document` / `Array Html.Node` -/

private partial def freezeNode (nodes : Array ArenaNode) (nid : NodeId) (depth maxDepth : Nat) :
    Except HtmlError (Option Node) := do
  if depth > maxDepth then
    throw (HtmlError.mkAt .limit {} s!"DOM tree nesting depth exceeds maxDepth ({maxDepth})")
  match nodes[nid]? with
  | none => return none
  | some (.doctype dt) => return some (.doctype dt)
  | some (.comment d) => return some (.comment d)
  | some (.text d) => return some (.text d)
  | some (.document _) => return none
  | some (.element tag ns attrs ch tcOpt _) =>
    let mut frozenCh : Array Node := Array.mkEmpty ch.size
    for cid in ch do
      if let some n ← freezeNode nodes cid (depth + 1) maxDepth then
        frozenCh := frozenCh.push n
    let frozenTc ←
      match tcOpt with
      | none => pure none
      | some tcId =>
        match nodes[tcId]? with
        | some (.document tcCh) =>
          let mut arr : Array Node := Array.mkEmpty tcCh.size
          for cid in tcCh do
            if let some n ← freezeNode nodes cid (depth + 1) maxDepth then
              arr := arr.push n
          pure (some arr)
        | _ => pure (some #[])
    return some (.element {
      tag := tag
      ns := ns
      attrs := attrs
      children := frozenCh
      templateContent := frozenTc
    })

def freezeDocument (st : TBState) : Except HtmlError Document := do
  let rootChildren := st.nodeChildren st.docId
  let mut out : Array Node := Array.mkEmpty rootChildren.size
  for cid in rootChildren do
    if let some n ← freezeNode st.nodes cid 0 st.limits.maxDepth then
      out := out.push n
  return { quirksMode := st.quirksMode, children := out }

def freezeFragment (st : TBState) (rootHtmlId : NodeId) : Except HtmlError (Array Node) := do
  let rootChildren := st.nodeChildren rootHtmlId
  let mut out : Array Node := Array.mkEmpty rootChildren.size
  for cid in rootChildren do
    if let some n ← freezeNode st.nodes cid 0 st.limits.maxDepth then
      out := out.push n
  return out

end TBState
end Html.Parser
