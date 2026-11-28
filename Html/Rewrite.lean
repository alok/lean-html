/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.Query

namespace Html.Rewrite

private def asciiLower (s : String) : String :=
  s.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def mapElementsArr (f : Element → Element) (nodes : Array Node) (i : Nat)
    (acc : Array Node) : Array Node :=
  if h : i < nodes.size then
    let node' := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let kids' := mapElementsArr f el.children 0 (Array.mkEmpty el.children.size)
        let tmpl' := match htc : el.templateContent with
          | some tc =>
            have _ := sizeOf_templateContent_lt nodes i h el heq tc htc
            some (mapElementsArr f tc 0 (Array.mkEmpty tc.size))
          | none => none
        .element (f { el with children := kids', templateContent := tmpl' })
      | other => other
    mapElementsArr f nodes (i + 1) (acc.push node')
  else acc
termination_by (sizeOf nodes, nodes.size - i)

/-- Map every `Element` bottom-up (children rewritten first, then parent). -/
def mapElements (f : Element → Element) (nodes : Array Node) : Array Node :=
  mapElementsArr f nodes 0 (Array.mkEmpty nodes.size)

private def filterMapNodesArr (f : Node → Option Node) (nodes : Array Node) (i : Nat)
    (acc : Array Node) : Array Node :=
  if h : i < nodes.size then
    let rebuilt := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let kids' := filterMapNodesArr f el.children 0 (Array.mkEmpty el.children.size)
        let tmpl' := match htc : el.templateContent with
          | some tc =>
            have _ := sizeOf_templateContent_lt nodes i h el heq tc htc
            some (filterMapNodesArr f tc 0 (Array.mkEmpty tc.size))
          | none => none
        .element { el with children := kids', templateContent := tmpl' }
      | other => other
    let acc' := match f rebuilt with
      | some n' => acc.push n'
      | none => acc
    filterMapNodesArr f nodes (i + 1) acc'
  else acc
termination_by (sizeOf nodes, nodes.size - i)

/-- Filter-map every `Node` bottom-up (`none` removes the node; `some n` replaces it). -/
def filterMapNodes (f : Node → Option Node) (nodes : Array Node) : Array Node :=
  filterMapNodesArr f nodes 0 (Array.mkEmpty nodes.size)

private def flatMapNodesArr (f : Node → Array Node) (nodes : Array Node) (i : Nat)
    (acc : Array Node) : Array Node :=
  if h : i < nodes.size then
    let rebuilt := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let kids' := flatMapNodesArr f el.children 0 (Array.mkEmpty el.children.size)
        let tmpl' := match htc : el.templateContent with
          | some tc =>
            have _ := sizeOf_templateContent_lt nodes i h el heq tc htc
            some (flatMapNodesArr f tc 0 (Array.mkEmpty tc.size))
          | none => none
        .element { el with children := kids', templateContent := tmpl' }
      | other => other
    flatMapNodesArr f nodes (i + 1) (acc ++ f rebuilt)
  else acc
termination_by (sizeOf nodes, nodes.size - i)

/-- Expand each `Node` bottom-up into 0, 1, or more nodes (e.g. unwrapping tags or injecting anchors). -/
def flatMapNodes (f : Node → Array Node) (nodes : Array Node) : Array Node :=
  flatMapNodesArr f nodes 0 (Array.mkEmpty nodes.size)

/-- Drop all elements matching any tag name in `tags` (ASCII case-insensitive), along with their subtrees. -/
def dropElements (tags : List String) (nodes : Array Node) : Array Node :=
  let lowerTags := tags.map asciiLower
  filterMapNodes (fun n =>
    match n with
    | .element el =>
      if lowerTags.contains (asciiLower el.tag) then none else some n
    | _ => some n) nodes

/-- Unwrap elements matching `pred` (keep their children, drop the wrapper tag). -/
def unwrapElements (pred : Element → Bool) (nodes : Array Node) : Array Node :=
  flatMapNodes (fun n =>
    match n with
    | .element el =>
      if pred el then el.children else #[n]
    | _ => #[n]) nodes

/-- Rewrite URL attributes (`href` on `a`/`area`/`link`, `src` on `img`/`script`/`source`) via `f`. -/
def rewriteLinks (f : String → String) (nodes : Array Node) : Array Node :=
  mapElements (fun el =>
    let tag := asciiLower el.tag
    if tag == "a" || tag == "area" || tag == "link" then
      match el.attr? "href" with
      | some u => el.setAttr "href" (f u)
      | none => el
    else if tag == "img" || tag == "script" || tag == "source" then
      match el.attr? "src" with
      | some u => el.setAttr "src" (f u)
      | none => el
    else el) nodes

private def isHtmlHeading (el : Element) : Bool :=
  if el.ns != .html then false
  else
    let t := asciiLower el.tag
    t == "h1" || t == "h2" || t == "h3" || t == "h4" || t == "h5" || t == "h6"

private def collectExistingIds (nodes : Array Node) (i : Nat) (a : IdAllocator) : IdAllocator :=
  if h : i < nodes.size then
    let a' := match heq : nodes[i] with
      | .element el =>
        have _ := sizeOf_children_lt nodes i h el heq
        let a1 := match el.attr? "id" with
          | some idVal => a.reserve idVal
          | none => a
        collectExistingIds el.children 0 a1
      | _ => a
    collectExistingIds nodes (i + 1) a'
  else a
termination_by (sizeOf nodes, nodes.size - i)

private def injectHeadingIdsArr (nodes : Array Node) (i : Nat) (acc : Array Node)
    (a : IdAllocator) : Array Node × IdAllocator :=
  if h : i < nodes.size then
    match heq : nodes[i] with
    | .element el =>
      have _ := sizeOf_children_lt nodes i h el heq
      let (kids', a1) := injectHeadingIdsArr el.children 0 (Array.mkEmpty el.children.size) a
      let elWithKids : Element := { el with children := kids' }
      let (el2, a2) :=
        if isHtmlHeading elWithKids then
          match elWithKids.attr? "id" with
          | some existing =>
            if existing.isEmpty then
              let (newId, a') := a1.alloc (IdAllocator.slugify elWithKids.textContent)
              (elWithKids.setAttr "id" newId, a')
            else
              (elWithKids, a1.reserve existing)
          | none =>
            let (newId, a') := a1.alloc (IdAllocator.slugify elWithKids.textContent)
            (elWithKids.setAttr "id" newId, a')
        else
          (elWithKids, a1)
      injectHeadingIdsArr nodes (i + 1) (acc.push (.element el2)) a2
    | other =>
      injectHeadingIdsArr nodes (i + 1) (acc.push other) a
  else (acc, a)
termination_by (sizeOf nodes, nodes.size - i)

/-- Allocate unique slugified `id` attributes for every `<h1>..<h6>` lacking one,
    pre-reserving all existing `id` attributes in the DOM so zero collisions can occur. -/
def injectHeadingIds (nodes : Array Node) (alloc : IdAllocator := {}) :
    Array Node × IdAllocator :=
  let preReserved := collectExistingIds nodes 0 alloc
  injectHeadingIdsArr nodes 0 (Array.mkEmpty nodes.size) preReserved

/-- Convenience document wrapper for `mapElements`. -/
def mapDocumentElements (f : Element → Element) (doc : Document) : Document :=
  { doc with children := mapElements f doc.children }

/-- Convenience document wrapper for `filterMapNodes`. -/
def filterMapDocument (f : Node → Option Node) (doc : Document) : Document :=
  { doc with children := filterMapNodes f doc.children }

end Html.Rewrite
