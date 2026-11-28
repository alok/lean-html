/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.Tokenizer
import Html.Parser.Tables
import Html.Parser.Arena

namespace Html.TreeBuilder

open Html.Parser
open Html.Parser.Tables

/-! ### Helper Predicates & Step Control -/

@[inline] private def isSpace (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\x0C' || c == ' '

private inductive StepResult where
  | done (st : TBState)
  | reprocess (st : TBState)
  | reprocessAs (mode : InsertionMode) (st : TBState)
  | stop (st : TBState)

/-- Generic RCDATA / RAWTEXT element parsing algorithm (§13.2.6.2). -/
private def parseGenericText (st : TBState) (tag : String) (attrs : Array Attr)
    (tokMode : TokenizerState) : Except HtmlError StepResult := do
  let (_, st1) ← st.insertHtmlElement tag attrs
  let st2 := { st1 with
    tok := st1.tok.setMode tokMode
    originalMode := st1.mode
    mode := .text
  }
  return .done st2

/-- Whether the token should be dispatched to HTML rules (vs. Foreign Content rules §13.2.6.1). -/
private def useHtmlRules (st : TBState) (tok : Token) : Bool :=
  if st.openElements.isEmpty then true
  else if tok == .eof then true
  else
    match st.adjustedCurrentNodeInfo? with
    | none => true
    | some (_, .html, _) => true
    | some (tag, ns, attrs) =>
      if TBState.isMathmlTextIntegrationPoint tag ns then
        match tok with
        | .startTag name _ _ => name != "mglyph" && name != "malignmark"
        | .character _ => true
        | _ => false
      else if ns == .mathml && tag == "annotation-xml" then
        match tok with
        | .startTag "svg" _ _ => true
        | .startTag _ _ _ | .character _ => TBState.isHtmlIntegrationPoint tag ns attrs
        | _ => false
      else if TBState.isHtmlIntegrationPoint tag ns attrs then
        match tok with
        | .startTag _ _ _ | .character _ => true
        | _ => false
      else
        false

/-! ### Insertion Mode Handlers (§13.2.6.4) -/

/-- §13.2.6.4.1 The "initial" insertion mode. -/
private def handleInitial (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .done st
    else return .reprocess { st with quirksMode := .quirks, mode := .beforeHtml }
  | .comment data =>
    return .done (← st.insertComment data (some st.docId))
  | .doctype dt =>
    let (nid, st1) ← st.allocNode (.doctype dt)
    let st2 := st1.appendChildRaw st1.docId nid
    let qm := if st2.isFragment then st2.quirksMode else computeQuirksMode dt
    return .done { st2 with quirksMode := qm, mode := .beforeHtml }
  | _ =>
    let qm := if st.isFragment then st.quirksMode else .quirks
    return .reprocess { st with quirksMode := qm, mode := .beforeHtml }

/-- §13.2.6.4.2 The "before html" insertion mode. -/
private def handleBeforeHtml (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .doctype _ => return .done st
  | .comment data => return .done (← st.insertComment data (some st.docId))
  | .character c =>
    if isSpace c then return .done st
    else
      let (htmlId, st1) ← st.createElement "html" .html #[]
      let st2 := st1.appendChildRaw st1.docId htmlId
      let st3 := { st2 with openElements := st2.openElements.push htmlId, mode := .beforeHead }
      return .reprocess st3
  | .startTag "html" attrs _ =>
    let (htmlId, st1) ← st.createElement "html" .html attrs
    let st2 := st1.appendChildRaw st1.docId htmlId
    return .done { st2 with openElements := st2.openElements.push htmlId, mode := .beforeHead }
  | .endTag name =>
    if name == "head" || name == "body" || name == "html" || name == "br" then
      let (htmlId, st1) ← st.createElement "html" .html #[]
      let st2 := st1.appendChildRaw st1.docId htmlId
      return .reprocess { st2 with openElements := st2.openElements.push htmlId, mode := .beforeHead }
    else
      return .done st
  | _ =>
    let (htmlId, st1) ← st.createElement "html" .html #[]
    let st2 := st1.appendChildRaw st1.docId htmlId
    return .reprocess { st2 with openElements := st2.openElements.push htmlId, mode := .beforeHead }

/-- §13.2.6.4.3 The "before head" insertion mode. -/
private def handleBeforeHead (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .done st
    else
      let (headId, st1) ← st.insertHtmlElement "head" #[]
      return .reprocess { st1 with headElement := some headId, mode := .inHead }
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .startTag "head" attrs _ =>
    let (headId, st1) ← st.insertHtmlElement "head" attrs
    return .done { st1 with headElement := some headId, mode := .inHead }
  | .endTag name =>
    if name == "head" || name == "body" || name == "html" || name == "br" then
      let (headId, st1) ← st.insertHtmlElement "head" #[]
      return .reprocess { st1 with headElement := some headId, mode := .inHead }
    else
      return .done st
  | _ =>
    let (headId, st1) ← st.insertHtmlElement "head" #[]
    return .reprocess { st1 with headElement := some headId, mode := .inHead }

/-- §13.2.6.4.4 The "in head" insertion mode. -/
private def handleInHead (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .done (← st.insertChar c)
    else return .reprocess { st.popOpen with mode := .afterHead }
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .startTag "base" attrs _ | .startTag "basefont" attrs _ | .startTag "bgsound" attrs _ | .startTag "link" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let (_, st1) ← st.insertHtmlElement tag attrs
    return .done st1.popOpen
  | .startTag "meta" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "meta" attrs
    return .done st1.popOpen
  | .startTag "title" attrs _ =>
    parseGenericText st "title" attrs .rcdata
  | .startTag "noscript" attrs _ =>
    if st.scriptingEnabled then
      parseGenericText st "noscript" attrs .rawtext
    else
      let (_, st1) ← st.insertHtmlElement "noscript" attrs
      return .done { st1 with mode := .inHeadNoscript }
  | .startTag "noframes" attrs _ | .startTag "style" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    parseGenericText st tag attrs .rawtext
  | .startTag "script" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "script" attrs
    return .done { st1 with
      tok := st1.tok.setMode .scriptData
      originalMode := st1.mode
      mode := .text
    }
  | .endTag "head" =>
    return .done { st.popOpen with mode := .afterHead }
  | .endTag "body" | .endTag "html" | .endTag "br" =>
    return .reprocess { st.popOpen with mode := .afterHead }
  | .startTag "template" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "template" attrs
    let st2 ← st1.pushFormattingMarker
    return .done { st2 with
      framesetOk := false
      mode := .inTemplate
      templateModes := st2.templateModes.push .inTemplate
    }
  | .endTag "template" =>
    if !st.hasHtmlElementOnStack "template" then
      return .done st
    let st1 := st.generateAllImpliedEndTagsThoroughly
    let st2 := st1.popUntilHtml "template"
    let st3 := st2.clearActiveFormattingUpToMarker
    let st4 := { st3 with templateModes := st3.templateModes.pop }
    return .done st4.resetInsertionMode
  | .startTag "head" _ _ => return .done st
  | .endTag _ => return .done st
  | _ =>
    return .reprocess { st.popOpen with mode := .afterHead }

/-- §13.2.6.4.5 The "in head noscript" insertion mode. -/
private def handleInHeadNoscript (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .endTag "noscript" =>
    return .done { st.popOpen with mode := .inHead }
  | .character c =>
    if isSpace c then return .reprocessAs .inHead st
    else return .reprocess { st.popOpen with mode := .inHead }
  | .comment _ => return .reprocessAs .inHead st
  | .startTag "basefont" _ _ | .startTag "bgsound" _ _ | .startTag "link" _ _
  | .startTag "meta" _ _ | .startTag "noframes" _ _ | .startTag "style" _ _ =>
    return .reprocessAs .inHead st
  | .endTag "br" =>
    return .reprocess { st.popOpen with mode := .inHead }
  | .startTag "head" _ _ | .startTag "noscript" _ _ => return .done st
  | .endTag _ => return .done st
  | _ =>
    return .reprocess { st.popOpen with mode := .inHead }

/-- §13.2.6.4.6 The "after head" insertion mode. -/
private def handleAfterHead (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .done (← st.insertChar c)
    else
      let (_, st1) ← st.insertHtmlElement "body" #[]
      return .reprocess { st1 with mode := .inBody }
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .startTag "body" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "body" attrs
    return .done { st1 with framesetOk := false, mode := .inBody }
  | .startTag "frameset" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "frameset" attrs
    return .done { st1 with mode := .inFrameset }
  | .startTag "base" _ _ | .startTag "basefont" _ _ | .startTag "bgsound" _ _
  | .startTag "link" _ _ | .startTag "meta" _ _ | .startTag "noframes" _ _
  | .startTag "script" _ _ | .startTag "style" _ _ | .startTag "template" _ _
  | .startTag "title" _ _ =>
    match st.headElement with
    | some headId =>
      let st1 := { st with openElements := st.openElements.push headId }
      -- Process using `inHead`, then remove headId from openElements!
      -- Wait: `template` or `title`/`style`/`script` pushes new nodes on stack; remove `headId` right after!
      let res ← handleInHead st1 tok
      match res with
      | .done s => return .done (s.removeFromOpenElements headId)
      | .reprocess s => return .reprocess (s.removeFromOpenElements headId)
      | .reprocessAs m s => return .reprocessAs m (s.removeFromOpenElements headId)
      | .stop s => return .stop (s.removeFromOpenElements headId)
    | none => return .done st
  | .endTag "template" => return .reprocessAs .inHead st
  | .endTag "body" | .endTag "html" | .endTag "br" =>
    let (_, st1) ← st.insertHtmlElement "body" #[]
    return .reprocess { st1 with mode := .inBody }
  | .startTag "head" _ _ => return .done st
  | .endTag _ => return .done st
  | _ =>
    let (_, st1) ← st.insertHtmlElement "body" #[]
    return .reprocess { st1 with mode := .inBody }

/-- §13.2.6.4.7 The "in body" insertion mode. -/
private def handleInBody (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character '\x00' => return .done st
  | .character c =>
    let st1 ← st.reconstructActiveFormatting
    let st2 ← st1.insertChar c
    let fOk := if isSpace c then st2.framesetOk else false
    return .done { st2 with framesetOk := fOk }
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" attrs _ =>
    if st.hasHtmlElementOnStack "template" then return .done st
    match st.openElements[0]? with
    | some htmlId => return .done (st.mergeMissingAttrs htmlId attrs)
    | none => return .done st
  | .startTag "base" _ _ | .startTag "basefont" _ _ | .startTag "bgsound" _ _
  | .startTag "link" _ _ | .startTag "meta" _ _ | .startTag "noframes" _ _
  | .startTag "script" _ _ | .startTag "style" _ _ | .startTag "template" _ _
  | .startTag "title" _ _ =>
    return .reprocessAs .inHead st
  | .endTag "template" =>
    return .reprocessAs .inHead st
  | .startTag "body" attrs _ =>
    if st.openElements.size < 2 then return .done st
    let secondId := st.openElements[1]!
    if !st.isHtmlTag secondId "body" || st.hasHtmlElementOnStack "template" then
      return .done st
    let st1 := st.mergeMissingAttrs secondId attrs
    return .done { st1 with framesetOk := false }
  | .startTag "frameset" attrs _ =>
    if st.openElements.size < 2 then return .done st
    let secondId := st.openElements[1]!
    if !st.isHtmlTag secondId "body" || !st.framesetOk then return .done st
    let st1 := st.detachNode secondId
    let mut s := st1
    while s.openElements.size > 1 do
      s := s.popOpen
    let (_, s2) ← s.insertHtmlElement "frameset" attrs
    return .done { s2 with mode := .inFrameset }
  | .eof =>
    if !st.templateModes.isEmpty then
      return .reprocessAs .inTemplate st
    return .stop st
  | .endTag "body" =>
    if !st.inScope "body" then return .done st
    return .done { st with mode := .afterBody }
  | .endTag "html" =>
    if !st.inScope "body" then return .done st
    return .reprocess { st with mode := .afterBody }
  | .startTag "address" attrs _ | .startTag "article" attrs _ | .startTag "aside" attrs _
  | .startTag "blockquote" attrs _ | .startTag "center" attrs _ | .startTag "details" attrs _
  | .startTag "dialog" attrs _ | .startTag "dir" attrs _ | .startTag "div" attrs _
  | .startTag "dl" attrs _ | .startTag "fieldset" attrs _ | .startTag "figcaption" attrs _
  | .startTag "figure" attrs _ | .startTag "footer" attrs _ | .startTag "header" attrs _
  | .startTag "hgroup" attrs _ | .startTag "main" attrs _ | .startTag "menu" attrs _
  | .startTag "nav" attrs _ | .startTag "ol" attrs _ | .startTag "p" attrs _
  | .startTag "search" attrs _ | .startTag "section" attrs _ | .startTag "summary" attrs _
  | .startTag "ul" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 := if st.inButtonScope "p" then st.closePElement else st
    let (_, st2) ← st1.insertHtmlElement tag attrs
    return .done st2
  | .startTag "h1" attrs _ | .startTag "h2" attrs _ | .startTag "h3" attrs _
  | .startTag "h4" attrs _ | .startTag "h5" attrs _ | .startTag "h6" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 := if st.inButtonScope "p" then st.closePElement else st
    let st2 :=
      match st1.currentNode? with
      | some cid => if st1.elemNs cid == Namespace.html && isHeadingTag (st1.elemTag cid) then st1.popOpen else st1
      | none => st1
    let (_, st3) ← st2.insertHtmlElement tag attrs
    return .done st3
  | .startTag "pre" attrs _ | .startTag "listing" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 := if st.inButtonScope "p" then st.closePElement else st
    let (_, st2) ← st1.insertHtmlElement tag attrs
    return .done { st2 with ignoreNextLf := true, framesetOk := false }
  | .startTag "form" attrs _ =>
    let hasTmpl := st.hasHtmlElementOnStack "template"
    if st.formElement.isSome && !hasTmpl then return .done st
    let st1 := if st.inButtonScope "p" then st.closePElement else st
    let (fid, st2) ← st1.insertHtmlElement "form" attrs
    let st3 := if hasTmpl then st2 else { st2 with formElement := some fid }
    return .done st3
  | .startTag "li" attrs _ =>
    let mut s := { st with framesetOk := false }
    let mut i := s.openElements.size
    while i > 0 do
      i := i - 1
      let nid := s.openElements[i]!
      if s.isHtmlTag nid "li" then
        s := s.generateImpliedEndTags (some "li")
        s := s.popUntilHtml "li"
        break
      else if isSpecialElement (s.elemTag nid) (s.elemNs nid) &&
              !(s.elemNs nid == .html && (let t := s.elemTag nid; t == "address" || t == "div" || t == "p")) then
        break
    if s.inButtonScope "p" then s := s.closePElement
    let (_, s2) ← s.insertHtmlElement "li" attrs
    return .done s2
  | .startTag "dd" attrs _ | .startTag "dt" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let mut s := { st with framesetOk := false }
    let mut i := s.openElements.size
    while i > 0 do
      i := i - 1
      let nid := s.openElements[i]!
      if s.isHtmlTag nid "dd" then
        s := s.generateImpliedEndTags (some "dd")
        s := s.popUntilHtml "dd"
        break
      else if s.isHtmlTag nid "dt" then
        s := s.generateImpliedEndTags (some "dt")
        s := s.popUntilHtml "dt"
        break
      else if isSpecialElement (s.elemTag nid) (s.elemNs nid) &&
              !(s.elemNs nid == .html && (let t := s.elemTag nid; t == "address" || t == "div" || t == "p")) then
        break
    if s.inButtonScope "p" then s := s.closePElement
    let (_, s2) ← s.insertHtmlElement tag attrs
    return .done s2
  | .startTag "plaintext" attrs _ =>
    let st1 := if st.inButtonScope "p" then st.closePElement else st
    let (_, st2) ← st1.insertHtmlElement "plaintext" attrs
    return .done { st2 with tok := st2.tok.setMode .plaintext }
  | .startTag "button" attrs _ =>
    let mut s := st
    if s.inScope "button" then
      s := s.generateImpliedEndTags none
      s := s.popUntilHtml "button"
    s ← s.reconstructActiveFormatting
    let (_, s2) ← s.insertHtmlElement "button" attrs
    return .done { s2 with framesetOk := false }
  | .endTag "address" | .endTag "article" | .endTag "aside" | .endTag "blockquote"
  | .endTag "button" | .endTag "center" | .endTag "details" | .endTag "dialog"
  | .endTag "dir" | .endTag "div" | .endTag "dl" | .endTag "fieldset"
  | .endTag "figcaption" | .endTag "figure" | .endTag "footer" | .endTag "header"
  | .endTag "hgroup" | .endTag "listing" | .endTag "main" | .endTag "menu"
  | .endTag "nav" | .endTag "ol" | .endTag "pre" | .endTag "search"
  | .endTag "section" | .endTag "summary" | .endTag "ul" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inScope tag then return .done st
    let st1 := st.generateImpliedEndTags none
    return .done (st1.popUntilHtml tag)
  | .endTag "form" =>
    if !st.hasHtmlElementOnStack "template" then
      let node? := st.formElement
      let st1 := { st with formElement := none }
      match node? with
      | none => return .done st1
      | some fid =>
        if !st1.inScopeId fid then return .done st1
        let st2 := st1.generateImpliedEndTags none
        return .done (st2.removeFromOpenElements fid)
    else
      if !st.inScope "form" then return .done st
      let st1 := st.generateImpliedEndTags none
      return .done (st1.popUntilHtml "form")
  | .endTag "p" =>
    let mut s := st
    if !s.inButtonScope "p" then
      let (_, s1) ← s.insertHtmlElement "p" #[]
      s := s1
    return .done s.closePElement
  | .endTag "li" =>
    if !st.inListItemScope "li" then return .done st
    let st1 := st.generateImpliedEndTags (some "li")
    return .done (st1.popUntilHtml "li")
  | .endTag "dd" | .endTag "dt" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inScope tag then return .done st
    let st1 := st.generateImpliedEndTags (some tag)
    return .done (st1.popUntilHtml tag)
  | .endTag "h1" | .endTag "h2" | .endTag "h3" | .endTag "h4" | .endTag "h5" | .endTag "h6" =>
    if !st.inScopePred isHeadingTag then return .done st
    let st1 := st.generateImpliedEndTags none
    return .done (st1.popUntilHtmlPred isHeadingTag)
  | .startTag "a" attrs _ =>
    let mut s := st
    -- Check if activeFormatting has an `a` after the last marker
    let mut foundA : Option NodeId := none
    let mut fi := s.activeFormatting.size
    while fi > 0 do
      fi := fi - 1
      match s.activeFormatting[fi]! with
      | .marker => break
      | .element id "a" _ => foundA := some id; break
      | _ => pure ()
    if let some aid := foundA then
      s ← s.runAdoptionAgency "a"
      s := s.removeFromActiveFormatting aid
      s := s.removeFromOpenElements aid
    s ← s.reconstructActiveFormatting
    let (nid, s2) ← s.insertHtmlElement "a" attrs
    let s3 ← s2.pushActiveFormatting nid "a" attrs
    return .done s3
  | .startTag "b" attrs _ | .startTag "big" attrs _ | .startTag "code" attrs _
  | .startTag "em" attrs _ | .startTag "font" attrs _ | .startTag "i" attrs _
  | .startTag "s" attrs _ | .startTag "small" attrs _ | .startTag "strike" attrs _
  | .startTag "strong" attrs _ | .startTag "tt" attrs _ | .startTag "u" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 ← st.reconstructActiveFormatting
    let (nid, st2) ← st1.insertHtmlElement tag attrs
    let st3 ← st2.pushActiveFormatting nid tag attrs
    return .done st3
  | .startTag "nobr" attrs _ =>
    let mut s ← st.reconstructActiveFormatting
    if s.inScope "nobr" then
      s ← s.runAdoptionAgency "nobr"
      s ← s.reconstructActiveFormatting
    let (nid, s2) ← s.insertHtmlElement "nobr" attrs
    let s3 ← s2.pushActiveFormatting nid "nobr" attrs
    return .done s3
  | .endTag "a" | .endTag "b" | .endTag "big" | .endTag "code" | .endTag "em"
  | .endTag "font" | .endTag "i" | .endTag "nobr" | .endTag "s" | .endTag "small"
  | .endTag "strike" | .endTag "strong" | .endTag "tt" | .endTag "u" =>
    let tag := match tok with | .endTag n => n | _ => ""
    return .done (← st.runAdoptionAgency tag)
  | .startTag "applet" attrs _ | .startTag "marquee" attrs _ | .startTag "object" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 ← st.reconstructActiveFormatting
    let (_, st2) ← st1.insertHtmlElement tag attrs
    let st3 ← st2.pushFormattingMarker
    return .done { st3 with framesetOk := false }
  | .endTag "applet" | .endTag "marquee" | .endTag "object" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inScope tag then return .done st
    let st1 := st.generateImpliedEndTags none
    let st2 := st1.popUntilHtml tag
    return .done st2.clearActiveFormattingUpToMarker
  | .startTag "table" attrs _ =>
    let st1 := if st.quirksMode != .quirks && st.inButtonScope "p" then st.closePElement else st
    let (_, st2) ← st1.insertHtmlElement "table" attrs
    return .done { st2 with framesetOk := false, mode := .inTable }
  | .endTag "br" =>
    let st1 ← st.reconstructActiveFormatting
    let (_, st2) ← st1.insertHtmlElement "br" #[]
    return .done { st2.popOpen with framesetOk := false }
  | .startTag "area" attrs _ | .startTag "br" attrs _ | .startTag "embed" attrs _
  | .startTag "img" attrs _ | .startTag "keygen" attrs _ | .startTag "wbr" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 ← st.reconstructActiveFormatting
    let (_, st2) ← st1.insertHtmlElement tag attrs
    return .done { st2.popOpen with framesetOk := false }
  | .startTag "input" attrs _ =>
    let st1 ← st.reconstructActiveFormatting
    let (_, st2) ← st1.insertHtmlElement "input" attrs
    let isHidden := attrs.any fun a => a.ns.isNone && a.name == "type" && a.value.toLower == "hidden"
    let fOk := if isHidden then st2.framesetOk else false
    return .done { st2.popOpen with framesetOk := fOk }
  | .startTag "param" attrs _ | .startTag "source" attrs _ | .startTag "track" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let (_, st1) ← st.insertHtmlElement tag attrs
    return .done st1.popOpen
  | .startTag "hr" attrs _ =>
    let st1 := if st.inButtonScope "p" then st.closePElement else st
    let (_, st2) ← st1.insertHtmlElement "hr" attrs
    return .done { st2.popOpen with framesetOk := false }
  | .startTag "image" attrs _ =>
    -- Historic HTML5 quirk: `<image>` becomes `<img>`!
    let st1 ← st.reconstructActiveFormatting
    let (_, st2) ← st1.insertHtmlElement "img" attrs
    return .done { st2.popOpen with framesetOk := false }
  | .startTag "textarea" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "textarea" attrs
    return .done { st1 with
      ignoreNextLf := true
      tok := st1.tok.setMode .rcdata
      originalMode := st1.mode
      framesetOk := false
      mode := .text
    }
  | .startTag "xmp" attrs _ =>
    let st1 := if st.inButtonScope "p" then st.closePElement else st
    let st2 ← st1.reconstructActiveFormatting
    let st3 := { st2 with framesetOk := false }
    parseGenericText st3 "xmp" attrs .rawtext
  | .startTag "iframe" attrs _ =>
    parseGenericText { st with framesetOk := false } "iframe" attrs .rawtext
  | .startTag "noembed" attrs _ =>
    parseGenericText st "noembed" attrs .rawtext
  | .startTag "noscript" attrs _ =>
    if st.scriptingEnabled then
      parseGenericText st "noscript" attrs .rawtext
    else
      let st1 ← st.reconstructActiveFormatting
      let (_, st2) ← st1.insertHtmlElement "noscript" attrs
      return .done st2
  | .startTag "select" attrs _ =>
    let st1 ← st.reconstructActiveFormatting
    let (_, st2) ← st1.insertHtmlElement "select" attrs
    let st3 := { st2 with framesetOk := false }
    let nextMode :=
      match st3.mode with
      | .inTable | .inCaption | .inTableBody | .inRow | .inCell => InsertionMode.inSelectInTable
      | _ => .inSelect
    return .done { st3 with mode := nextMode }
  | .startTag "optgroup" attrs _ | .startTag "option" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 :=
      match st.currentNode? with
      | some cid => if st.isHtmlTag cid "option" then st.popOpen else st
      | none => st
    let st2 ← st1.reconstructActiveFormatting
    let (_, st3) ← st2.insertHtmlElement tag attrs
    return .done st3
  | .startTag "rb" attrs _ | .startTag "rtc" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 := if st.inScope "ruby" then st.generateImpliedEndTags none else st
    let (_, st2) ← st1.insertHtmlElement tag attrs
    return .done st2
  | .startTag "rp" attrs _ | .startTag "rt" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 := if st.inScope "ruby" then st.generateImpliedEndTags (some "rtc") else st
    let (_, st2) ← st1.insertHtmlElement tag attrs
    return .done st2
  | .startTag "math" attrs selfClosing =>
    let st1 ← st.reconstructActiveFormatting
    let adjAttrs := adjustForeignAttrs (adjustMathmlAttrs attrs)
    let (_, st2) ← st1.insertForeignElement "math" .mathml adjAttrs
    let st3 := if selfClosing then st2.popOpen else st2
    return .done st3
  | .startTag "svg" attrs selfClosing =>
    let st1 ← st.reconstructActiveFormatting
    let adjAttrs := adjustForeignAttrs (adjustSvgAttrs attrs)
    let (_, st2) ← st1.insertForeignElement "svg" .svg adjAttrs
    let st3 := if selfClosing then st2.popOpen else st2
    return .done st3
  | .startTag "caption" _ _ | .startTag "col" _ _ | .startTag "colgroup" _ _
  | .startTag "frame" _ _ | .startTag "head" _ _ | .startTag "tbody" _ _
  | .startTag "td" _ _ | .startTag "tfoot" _ _ | .startTag "th" _ _
  | .startTag "thead" _ _ | .startTag "tr" _ _ =>
    return .done st
  | .startTag name attrs _ =>
    let st1 ← st.reconstructActiveFormatting
    let (_, st2) ← st1.insertHtmlElement name attrs
    return .done st2
  | .endTag name =>
    -- "Any other end tag" in `inBody` (read-only search first so `st` stays RC == 1!)
    let targetId? : Option NodeId := Id.run do
      let mut i := st.openElements.size
      while i > 0 do
        i := i - 1
        let nid := st.openElements[i]!
        if st.isHtmlTag nid name then
          return some nid
        else if isSpecialElement (st.elemTag nid) (st.elemNs nid) then
          return none
      return none
    match targetId? with
    | some nid =>
      let mut s := st.generateImpliedEndTags (some name)
      while !s.openElements.isEmpty do
        let top := s.openElements.back!
        s := s.popOpen
        if top == nid then break
      return .done s
    | none => return .done st

/-- §13.2.6.4.8 The "text" insertion mode. -/
private def handleText (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c => return .done (← st.insertChar c)
  | .eof =>
    return .reprocess { st.popOpen with mode := st.originalMode }
  | .endTag _ =>
    return .done { st.popOpen with mode := st.originalMode }
  | _ => return .done st

/-- Helper for "in table" foster-parented processing via `inBody` (keeping `fosterParenting := true`
    even when `inBody` delegates to `inHead`, e.g. `<meta>`/`<title>` inside `<table>`!). -/
private def handleInTableFoster (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  let res ← handleInBody { st with fosterParenting := true } tok
  let res2 ←
    match res with
    | .reprocessAs .inHead s => handleInHead s tok
    | other => pure other
  match res2 with
  | .done s => return .done { s with fosterParenting := false }
  | .reprocess s => return .reprocess { s with fosterParenting := false }
  | .reprocessAs m s => return .reprocessAs m { s with fosterParenting := false }
  | .stop s => return .stop { s with fosterParenting := false }

/-- §13.2.6.4.9 The "in table" insertion mode. -/
private def handleInTable (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character _ =>
    let curIsTablePart : Bool :=
      match st.currentNode? with
      | some cid =>
        st.elemNs cid == Namespace.html &&
        (let t := st.elemTag cid; t == "table" || t == "tbody" || t == "template" || t == "tfoot" || t == "thead" || t == "tr")
      | none => false
    if curIsTablePart then
      return .reprocess { st with
        pendingTableChars := #[]
        originalMode := st.mode
        mode := .inTableText
      }
    else
      handleInTableFoster st tok
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "caption" attrs _ =>
    let st1 := st.clearStackBackToTableContext
    let st2 ← st1.pushFormattingMarker
    let (_, st3) ← st2.insertHtmlElement "caption" attrs
    return .done { st3 with mode := .inCaption }
  | .startTag "colgroup" attrs _ =>
    let st1 := st.clearStackBackToTableContext
    let (_, st2) ← st1.insertHtmlElement "colgroup" attrs
    return .done { st2 with mode := .inColumnGroup }
  | .startTag "col" _ _ =>
    let st1 := st.clearStackBackToTableContext
    let (_, st2) ← st1.insertHtmlElement "colgroup" #[]
    return .reprocess { st2 with mode := .inColumnGroup }
  | .startTag "tbody" attrs _ | .startTag "tfoot" attrs _ | .startTag "thead" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 := st.clearStackBackToTableContext
    let (_, st2) ← st1.insertHtmlElement tag attrs
    return .done { st2 with mode := .inTableBody }
  | .startTag "td" _ _ | .startTag "th" _ _ | .startTag "tr" _ _ =>
    let st1 := st.clearStackBackToTableContext
    let (_, st2) ← st1.insertHtmlElement "tbody" #[]
    return .reprocess { st2 with mode := .inTableBody }
  | .startTag "table" _ _ =>
    if !st.inTableScope "table" then return .done st
    let st1 := st.popUntilHtml "table"
    return .reprocess st1.resetInsertionMode
  | .endTag "table" =>
    if !st.inTableScope "table" then return .done st
    let st1 := st.popUntilHtml "table"
    return .done st1.resetInsertionMode
  | .endTag "body" | .endTag "caption" | .endTag "col" | .endTag "colgroup"
  | .endTag "html" | .endTag "tbody" | .endTag "td" | .endTag "tfoot"
  | .endTag "th" | .endTag "thead" | .endTag "tr" =>
    return .done st
  | .startTag "style" _ _ | .startTag "script" _ _ | .startTag "template" _ _ | .endTag "template" =>
    return .reprocessAs .inHead st
  | .startTag "input" attrs _ =>
    let isHidden := attrs.any fun a => a.ns.isNone && a.name == "type" && a.value.toLower == "hidden"
    if isHidden then
      let (_, st1) ← st.insertHtmlElement "input" attrs
      return .done st1.popOpen
    else
      handleInTableFoster st tok
  | .startTag "form" attrs _ =>
    if st.hasHtmlElementOnStack "template" || st.formElement.isSome then return .done st
    let (fid, st1) ← st.insertHtmlElement "form" attrs
    return .done { st1.popOpen with formElement := some fid }
  | .eof =>
    return .reprocessAs .inBody st
  | _ =>
    handleInTableFoster st tok

/-- §13.2.6.4.10 The "in table text" insertion mode. -/
private def handleInTableText (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character '\x00' => return .done st
  | .character c =>
    let arr := st.pendingTableChars
    let st1 := { st with pendingTableChars := #[] }
    return .done { st1 with pendingTableChars := arr.push c }
  | _ =>
    let chars := st.pendingTableChars
    let mut s := { st with pendingTableChars := #[] }
    let hasNonSpace := chars.any fun c => !isSpace c
    if hasNonSpace then
      -- Reconstruct & foster-parent every pending character using inBody rules!
      s := { s with fosterParenting := true }
      for c in chars do
        let res ← handleInBody s (.character c)
        s := match res with | .done s' | .reprocess s' | .reprocessAs _ s' | .stop s' => s'
      s := { s with fosterParenting := false }
    else
      for c in chars do
        s ← s.insertChar c
    return .reprocess { s with mode := s.originalMode }

/-- §13.2.6.4.11 The "in caption" insertion mode. -/
private def handleInCaption (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .endTag "caption" =>
    if !st.inTableScope "caption" then return .done st
    let st1 := st.generateImpliedEndTags none
    let st2 := st1.popUntilHtml "caption"
    let st3 := st2.clearActiveFormattingUpToMarker
    return .done { st3 with mode := .inTable }
  | .startTag "caption" _ _ | .startTag "col" _ _ | .startTag "colgroup" _ _
  | .startTag "tbody" _ _ | .startTag "td" _ _ | .startTag "tfoot" _ _
  | .startTag "th" _ _ | .startTag "thead" _ _ | .startTag "tr" _ _
  | .endTag "table" =>
    if !st.inTableScope "caption" then return .done st
    let st1 := st.generateImpliedEndTags none
    let st2 := st1.popUntilHtml "caption"
    let st3 := st2.clearActiveFormattingUpToMarker
    return .reprocess { st3 with mode := .inTable }
  | .endTag "body" | .endTag "col" | .endTag "colgroup" | .endTag "html"
  | .endTag "tbody" | .endTag "td" | .endTag "tfoot" | .endTag "th"
  | .endTag "thead" | .endTag "tr" =>
    return .done st
  | _ => return .reprocessAs .inBody st

/-- §13.2.6.4.12 The "in column group" insertion mode. -/
private def handleInColumnGroup (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .done (← st.insertChar c)
    else
      match st.currentNode? with
      | some cid =>
        if !st.isHtmlTag cid "colgroup" then return .done st
        return .reprocess { st.popOpen with mode := .inTable }
      | none => return .done st
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .startTag "col" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "col" attrs
    return .done st1.popOpen
  | .endTag "colgroup" =>
    match st.currentNode? with
    | some cid =>
      if !st.isHtmlTag cid "colgroup" then return .done st
      return .done { st.popOpen with mode := .inTable }
    | none => return .done st
  | .endTag "col" => return .done st
  | .startTag "template" _ _ | .endTag "template" =>
    return .reprocessAs .inHead st
  | .eof => return .reprocessAs .inBody st
  | _ =>
    match st.currentNode? with
    | some cid =>
      if !st.isHtmlTag cid "colgroup" then return .done st
      return .reprocess { st.popOpen with mode := .inTable }
    | none => return .done st

/-- §13.2.6.4.13 The "in table body" insertion mode. -/
private def handleInTableBody (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .startTag "tr" attrs _ =>
    let st1 := st.clearStackBackToTableBodyContext
    let (_, st2) ← st1.insertHtmlElement "tr" attrs
    return .done { st2 with mode := .inRow }
  | .startTag "th" _ _ | .startTag "td" _ _ =>
    let st1 := st.clearStackBackToTableBodyContext
    let (_, st2) ← st1.insertHtmlElement "tr" #[]
    return .reprocess { st2 with mode := .inRow }
  | .endTag "tbody" | .endTag "tfoot" | .endTag "thead" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inTableScope tag then return .done st
    let st1 := st.clearStackBackToTableBodyContext
    return .done { st1.popOpen with mode := .inTable }
  | .startTag "caption" _ _ | .startTag "col" _ _ | .startTag "colgroup" _ _
  | .startTag "tbody" _ _ | .startTag "tfoot" _ _ | .startTag "thead" _ _
  | .endTag "table" =>
    if !st.inTableScopePred (fun t => t == "tbody" || t == "thead" || t == "tfoot") then
      return .done st
    let st1 := st.clearStackBackToTableBodyContext
    return .reprocess { st1.popOpen with mode := .inTable }
  | .endTag "body" | .endTag "caption" | .endTag "col" | .endTag "colgroup"
  | .endTag "html" | .endTag "td" | .endTag "th" | .endTag "tr" =>
    return .done st
  | _ => return .reprocessAs .inTable st

/-- §13.2.6.4.14 The "in row" insertion mode. -/
private def handleInRow (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .startTag "th" attrs _ | .startTag "td" attrs _ =>
    let tag := match tok with | .startTag n _ _ => n | _ => ""
    let st1 := st.clearStackBackToTableRowContext
    let (_, st2) ← st1.insertHtmlElement tag attrs
    let st3 ← st2.pushFormattingMarker
    return .done { st3 with mode := .inCell }
  | .endTag "tr" =>
    if !st.inTableScope "tr" then return .done st
    let st1 := st.clearStackBackToTableRowContext
    return .done { st1.popOpen with mode := .inTableBody }
  | .startTag "caption" _ _ | .startTag "col" _ _ | .startTag "colgroup" _ _
  | .startTag "tbody" _ _ | .startTag "tfoot" _ _ | .startTag "thead" _ _
  | .startTag "tr" _ _ | .endTag "table" =>
    if !st.inTableScope "tr" then return .done st
    let st1 := st.clearStackBackToTableRowContext
    return .reprocess { st1.popOpen with mode := .inTableBody }
  | .endTag "tbody" | .endTag "tfoot" | .endTag "thead" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inTableScope tag then return .done st
    if !st.inTableScope "tr" then return .done st
    let st1 := st.clearStackBackToTableRowContext
    return .reprocess { st1.popOpen with mode := .inTableBody }
  | .endTag "body" | .endTag "caption" | .endTag "col" | .endTag "colgroup"
  | .endTag "html" | .endTag "td" | .endTag "th" =>
    return .done st
  | _ => return .reprocessAs .inTable st

/-- Close the current `<td>` or `<th>` cell (§13.2.6.4.15). -/
private def closeCell (st : TBState) : TBState :=
  let st1 := st.generateImpliedEndTags none
  let st2 := st1.popUntilHtmlPred (fun t => t == "td" || t == "th")
  let st3 := st2.clearActiveFormattingUpToMarker
  { st3 with mode := .inRow }

/-- §13.2.6.4.15 The "in cell" insertion mode. -/
private def handleInCell (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .endTag "td" | .endTag "th" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inTableScope tag then return .done st
    let st1 := st.generateImpliedEndTags none
    let st2 := st1.popUntilHtml tag
    let st3 := st2.clearActiveFormattingUpToMarker
    return .done { st3 with mode := .inRow }
  | .startTag "caption" _ _ | .startTag "col" _ _ | .startTag "colgroup" _ _
  | .startTag "tbody" _ _ | .startTag "td" _ _ | .startTag "tfoot" _ _
  | .startTag "th" _ _ | .startTag "thead" _ _ | .startTag "tr" _ _ =>
    if !st.inTableScopePred (fun t => t == "td" || t == "th") then return .done st
    return .reprocess (closeCell st)
  | .endTag "body" | .endTag "caption" | .endTag "col" | .endTag "colgroup" | .endTag "html" =>
    return .done st
  | .endTag "table" | .endTag "tbody" | .endTag "tfoot" | .endTag "thead" | .endTag "tr" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inTableScope tag then return .done st
    return .reprocess (closeCell st)
  | _ => return .reprocessAs .inBody st

/-- §13.2.6.4.16 The "in select" insertion mode. -/
private def handleInSelect (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character '\x00' => return .done st
  | .character c => return .done (← st.insertChar c)
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .startTag "option" attrs _ =>
    let st1 :=
      match st.currentNode? with
      | some cid => if st.isHtmlTag cid "option" then st.popOpen else st
      | none => st
    let (_, st2) ← st1.insertHtmlElement "option" attrs
    return .done st2
  | .startTag "optgroup" attrs _ =>
    let st1 :=
      match st.currentNode? with
      | some cid => if st.isHtmlTag cid "option" then st.popOpen else st
      | none => st
    let st2 :=
      match st1.currentNode? with
      | some cid => if st1.isHtmlTag cid "optgroup" then st1.popOpen else st1
      | none => st1
    let (_, st3) ← st2.insertHtmlElement "optgroup" attrs
    return .done st3
  | .startTag "hr" attrs _ =>
    let st1 :=
      match st.currentNode? with
      | some cid => if st.isHtmlTag cid "option" then st.popOpen else st
      | none => st
    let st2 :=
      match st1.currentNode? with
      | some cid => if st1.isHtmlTag cid "optgroup" then st1.popOpen else st1
      | none => st1
    let (_, st3) ← st2.insertHtmlElement "hr" attrs
    return .done st3.popOpen
  | .endTag "optgroup" =>
    let mut s := st
    if s.openElements.size >= 2 then
      let top := s.openElements.back!
      let prev := s.openElements[s.openElements.size - 2]!
      if s.isHtmlTag top "option" && s.isHtmlTag prev "optgroup" then
        s := s.popOpen
    match s.currentNode? with
    | some cid => if s.isHtmlTag cid "optgroup" then return .done s.popOpen else return .done s
    | none => return .done s
  | .endTag "option" =>
    match st.currentNode? with
    | some cid => if st.isHtmlTag cid "option" then return .done st.popOpen else return .done st
    | none => return .done st
  | .endTag "select" =>
    if !st.inSelectScope "select" then return .done st
    let st1 := st.popUntilHtml "select"
    return .done st1.resetInsertionMode
  | .startTag "select" _ _ =>
    if !st.inSelectScope "select" then return .done st
    let st1 := st.popUntilHtml "select"
    return .done st1.resetInsertionMode
  | .startTag "input" _ _ | .startTag "keygen" _ _ | .startTag "textarea" _ _ =>
    if !st.inSelectScope "select" then return .done st
    let st1 := st.popUntilHtml "select"
    return .reprocess st1.resetInsertionMode
  | .startTag "script" _ _ | .startTag "template" _ _ | .endTag "template" =>
    return .reprocessAs .inHead st
  | .eof => return .reprocessAs .inBody st
  | _ => return .done st

/-- §13.2.6.4.17 The "in select in table" insertion mode. -/
private def handleInSelectInTable (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .startTag "caption" _ _ | .startTag "table" _ _ | .startTag "tbody" _ _
  | .startTag "tfoot" _ _ | .startTag "thead" _ _ | .startTag "tr" _ _
  | .startTag "td" _ _ | .startTag "th" _ _ =>
    let st1 := st.popUntilHtml "select"
    return .reprocess st1.resetInsertionMode
  | .endTag "caption" | .endTag "table" | .endTag "tbody" | .endTag "tfoot"
  | .endTag "thead" | .endTag "tr" | .endTag "td" | .endTag "th" =>
    let tag := match tok with | .endTag n => n | _ => ""
    if !st.inTableScope tag then return .done st
    let st1 := st.popUntilHtml "select"
    return .reprocess st1.resetInsertionMode
  | _ => return .reprocessAs .inSelect st

/-- §13.2.6.4.18 The "in template" insertion mode. -/
private def handleInTemplate (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character _ | .comment _ | .doctype _ => return .reprocessAs .inBody st
  | .startTag "base" _ _ | .startTag "basefont" _ _ | .startTag "bgsound" _ _
  | .startTag "link" _ _ | .startTag "meta" _ _ | .startTag "noframes" _ _
  | .startTag "script" _ _ | .startTag "style" _ _ | .startTag "template" _ _
  | .startTag "title" _ _ | .endTag "template" =>
    return .reprocessAs .inHead st
  | .startTag "caption" _ _ | .startTag "colgroup" _ _ | .startTag "tbody" _ _
  | .startTag "tfoot" _ _ | .startTag "thead" _ _ =>
    let st1 := { st with templateModes := st.templateModes.pop.push .inTable, mode := .inTable }
    return .reprocess st1
  | .startTag "col" _ _ =>
    let st1 := { st with templateModes := st.templateModes.pop.push .inColumnGroup, mode := .inColumnGroup }
    return .reprocess st1
  | .startTag "tr" _ _ =>
    let st1 := { st with templateModes := st.templateModes.pop.push .inTableBody, mode := .inTableBody }
    return .reprocess st1
  | .startTag "td" _ _ | .startTag "th" _ _ =>
    let st1 := { st with templateModes := st.templateModes.pop.push .inRow, mode := .inRow }
    return .reprocess st1
  | .startTag _ _ _ =>
    let st1 := { st with templateModes := st.templateModes.pop.push .inBody, mode := .inBody }
    return .reprocess st1
  | .endTag _ => return .done st
  | .eof =>
    if !st.hasHtmlElementOnStack "template" then return .stop st
    let st1 := st.popUntilHtml "template"
    let st2 := st1.clearActiveFormattingUpToMarker
    let st3 := { st2 with templateModes := st2.templateModes.pop }
    return .reprocess st3.resetInsertionMode

/-- §13.2.6.4.19 The "after body" insertion mode. -/
private def handleAfterBody (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .reprocessAs .inBody st
    else return .reprocess { st with mode := .inBody }
  | .comment data =>
    let target := st.openElements[0]?.getD st.docId
    return .done (← st.insertComment data (some target))
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .endTag "html" =>
    if st.isFragment then return .done st
    return .done { st with mode := .afterAfterBody }
  | .eof => return .stop st
  | _ => return .reprocess { st with mode := .inBody }

/-- §13.2.6.4.20 The "in frameset" insertion mode. -/
private def handleInFrameset (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .done (← st.insertChar c)
    else return .done st
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .startTag "frameset" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "frameset" attrs
    return .done st1
  | .endTag "frameset" =>
    match st.currentNode? with
    | some cid =>
      if st.isHtmlTag cid "html" then return .done st
      let st1 := st.popOpen
      if !st1.isFragment then
        match st1.currentNode? with
        | some cid2 =>
          if !st1.isHtmlTag cid2 "frameset" then
            return .done { st1 with mode := .afterFrameset }
        | none => pure ()
      return .done st1
    | none => return .done st
  | .startTag "frame" attrs _ =>
    let (_, st1) ← st.insertHtmlElement "frame" attrs
    return .done st1.popOpen
  | .startTag "noframes" _ _ => return .reprocessAs .inHead st
  | .eof => return .stop st
  | _ => return .done st

/-- §13.2.6.4.21 The "after frameset" insertion mode. -/
private def handleAfterFrameset (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character c =>
    if isSpace c then return .done (← st.insertChar c)
    else return .done st
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .endTag "html" => return .done { st with mode := .afterAfterFrameset }
  | .startTag "noframes" _ _ => return .reprocessAs .inHead st
  | .eof => return .stop st
  | _ => return .done st

/-- §13.2.6.4.22 The "after after body" insertion mode. -/
private def handleAfterAfterBody (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .comment data => return .done (← st.insertComment data (some st.docId))
  | .doctype _ => return .reprocessAs .inBody st
  | .character c =>
    if isSpace c then return .reprocessAs .inBody st
    else return .reprocess { st with mode := .inBody }
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .eof => return .stop st
  | _ => return .reprocess { st with mode := .inBody }

/-- §13.2.6.4.23 The "after after frameset" insertion mode. -/
private def handleAfterAfterFrameset (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .comment data => return .done (← st.insertComment data (some st.docId))
  | .doctype _ => return .reprocessAs .inBody st
  | .character c =>
    if isSpace c then return .reprocessAs .inBody st
    else return .done st
  | .startTag "html" _ _ => return .reprocessAs .inBody st
  | .eof => return .stop st
  | .startTag "noframes" _ _ => return .reprocessAs .inHead st
  | _ => return .done st

/-- §13.2.6.5 Rules for parsing tokens in foreign content (SVG & MathML). -/
private def handleForeignContent (st : TBState) (tok : Token) : Except HtmlError StepResult := do
  match tok with
  | .character '\x00' =>
    return .done (← st.insertChar '\uFFFD')
  | .character c =>
    let st1 ← st.insertChar c
    let fOk := if isSpace c then st1.framesetOk else false
    return .done { st1 with framesetOk := fOk }
  | .comment data => return .done (← st.insertComment data)
  | .doctype _ => return .done st
  | .startTag name attrs selfClosing =>
    if isForeignBreakoutStartTag name attrs then
      -- Break out of foreign content back to HTML (note: in fragment mode, don't pop the root `html` element!)
      let mut s := st
      while s.openElements.size > 1 do
        match s.currentNode? with
        | none => break
        | some cid =>
          let tag := s.elemTag cid
          let ns := s.elemNs cid
          let curAttrs := s.elemAttrs cid
          if ns == .html || TBState.isMathmlTextIntegrationPoint tag ns || TBState.isHtmlIntegrationPoint tag ns curAttrs then
            break
          s := s.popOpen
      return .reprocessAs s.mode s
    else
      let curNs :=
        match st.adjustedCurrentNodeInfo? with
        | some (_, ns, _) => ns
        | none => .html
      let adjTag := if curNs == .svg then adjustSvgTagName name else name
      let adjAttrs1 :=
        match curNs with
        | .mathml => adjustMathmlAttrs attrs
        | .svg => adjustSvgAttrs attrs
        | .html => attrs
      let adjAttrs := adjustForeignAttrs adjAttrs1
      let (_, st1) ← st.insertForeignElement adjTag curNs adjAttrs
      let st2 := if selfClosing then st1.popOpen else st1
      return .done st2
  | .endTag "br" | .endTag "p" =>
    let mut s := st
    while s.openElements.size > 1 do
      match s.currentNode? with
      | none => break
      | some cid =>
        let tag := s.elemTag cid
        let ns := s.elemNs cid
        let curAttrs := s.elemAttrs cid
        if ns == .html || TBState.isMathmlTextIntegrationPoint tag ns || TBState.isHtmlIntegrationPoint tag ns curAttrs then
          break
        s := s.popOpen
    return .reprocessAs s.mode s
  | .endTag name =>
    -- Read-only search first so `st` keeps RC == 1 across foreign end tags!
    let action : Option (Option NodeId) := Id.run do
      let mut i := st.openElements.size
      if i == 0 then return none
      i := i - 1
      let mut first := true
      while true do
        let nid := st.openElements[i]!
        if !first && st.elemNs nid == .html then
          return some none -- reprocess as HTML
        first := false
        if (st.elemTag nid).toLower == name then
          return some (some nid) -- pop up to and including `nid`
        if i == 0 then
          return none
        i := i - 1
      return none
    match action with
    | none => return .done st
    | some none => return .reprocessAs st.mode st
    | some (some nid) =>
      let mut s := st
      while !s.openElements.isEmpty do
        let top := s.openElements.back!
        s := s.popOpen
        if top == nid then break
      return .done s
  | .eof => return .reprocessAs st.mode st

/-- Dispatch a single step for a specific HTML insertion mode. -/
private def stepHtmlMode (mode : InsertionMode) (st : TBState) (tok : Token) :
    Except HtmlError StepResult :=
  match mode with
  | .initial => handleInitial st tok
  | .beforeHtml => handleBeforeHtml st tok
  | .beforeHead => handleBeforeHead st tok
  | .inHead => handleInHead st tok
  | .inHeadNoscript => handleInHeadNoscript st tok
  | .afterHead => handleAfterHead st tok
  | .inBody => handleInBody st tok
  | .text => handleText st tok
  | .inTable => handleInTable st tok
  | .inTableText => handleInTableText st tok
  | .inCaption => handleInCaption st tok
  | .inColumnGroup => handleInColumnGroup st tok
  | .inTableBody => handleInTableBody st tok
  | .inRow => handleInRow st tok
  | .inCell => handleInCell st tok
  | .inSelect => handleInSelect st tok
  | .inSelectInTable => handleInSelectInTable st tok
  | .inTemplate => handleInTemplate st tok
  | .afterBody => handleAfterBody st tok
  | .inFrameset => handleInFrameset st tok
  | .afterFrameset => handleAfterFrameset st tok
  | .afterAfterBody => handleAfterAfterBody st tok
  | .afterAfterFrameset => handleAfterAfterFrameset st tok

/-- Tail-recursive token dispatcher (strictly Perceus RC-1 linear in `st` — zero `while`+`return` state retention!). -/
private def dispatchTokenLoop (st : TBState) (tok : Token) (forceMode : Option InsertionMode) :
    Nat → Except HtmlError (Bool × TBState)
  | 0 => pure (false, st)
  | fuel + 1 => do
    let res ←
      match forceMode with
      | some m => stepHtmlMode m st tok
      | none =>
        if useHtmlRules st tok then
          stepHtmlMode st.mode st tok
        else
          handleForeignContent st tok
    match res with
    | .done st' => pure (false, st')
    | .reprocess st' => dispatchTokenLoop st' tok none fuel
    | .reprocessAs m st' => dispatchTokenLoop st' tok (some m) fuel
    | .stop st' => pure (true, st')

/-- Dispatch one token through the tree builder (handling all `reprocess` transitions cleanly).
    Returns `(shouldStop, newState)`. -/
@[inline] private def dispatchToken (st : TBState) (tok : Token) : Except HtmlError (Bool × TBState) :=
  dispatchTokenLoop st tok none 128

/-- Main tail-recursive pull loop driving Tokenizer + TreeBuilder together until EOF/stop.
    Strictly RC-1 linear in both `TBState` and `Tokenizer.State` (zero `ForInStep` allocations),
    with a spec-identical bulk text-run fast path for `.inBody`/`.text` HTML text runs. -/
private partial def runTreeBuilder (st : TBState) : Except HtmlError TBState := do
  let cdata := st.allowCdata
  -- Spec-identical bulk text fast path for HTML `inBody` (.data) and `text` (.rcdata/.rawtext/.scriptData)
  if !cdata && !st.ignoreNextLf && !st.openElements.isEmpty then
    if st.mode == .inBody && st.tok.mode == .data then
      let tok0 := st.tok
      let st0 := { st with tok := default }
      let (runOpt, tok1) := tok0.takeTextRun true
      let st1 := { st0 with tok := tok1 }
      if let some (chunk, hasNonSpace) := runOpt then
        let st2 ← st1.reconstructActiveFormatting
        let st3 ← st2.insertText chunk
        let st4 := if hasNonSpace then { st3 with framesetOk := false } else st3
        return (← runTreeBuilder st4)
      else
        let tok0' := st1.tok
        let st0' := { st1 with tok := default }
        let (tok, tok') ← Tokenizer.nextToken tok0' false
        let st2 := { st0' with tok := tok' }
        let (stopped, st3) ← dispatchToken st2 tok
        if stopped || tok == .eof then pure st3
        else runTreeBuilder st3
    else if st.mode == .text &&
            (st.tok.mode == .rawtext || st.tok.mode == .scriptData || st.tok.mode == .rcdata) then
      let stopAtAmp := st.tok.mode == .rcdata
      let tok0 := st.tok
      let st0 := { st with tok := default }
      let (runOpt, tok1) := tok0.takeTextRun stopAtAmp
      let st1 := { st0 with tok := tok1 }
      if let some (chunk, _) := runOpt then
        let st2 ← st1.insertText chunk
        return (← runTreeBuilder st2)
      else
        let tok0' := st1.tok
        let st0' := { st1 with tok := default }
        let (tok, tok') ← Tokenizer.nextToken tok0' false
        let st2 := { st0' with tok := tok' }
        let (stopped, st3) ← dispatchToken st2 tok
        if stopped || tok == .eof then pure st3
        else runTreeBuilder st3
    else
      let tok0 := st.tok
      let st0 := { st with tok := default }
      let (tok, tok') ← Tokenizer.nextToken tok0 false
      let st1 := { st0 with tok := tok' }
      let (stopped, st2) ← dispatchToken st1 tok
      if stopped || tok == .eof then pure st2
      else runTreeBuilder st2
  else
    let tok0 := st.tok
    let st0 := { st with tok := default }
    let (tok, tok') ← Tokenizer.nextToken tok0 cdata
    let st1 := { st0 with tok := tok' }
    if st1.ignoreNextLf then
      let st2 := { st1 with ignoreNextLf := false }
      if tok == .character '\n' then
        runTreeBuilder st2
      else
        let (stopped, st3) ← dispatchToken st2 tok
        if stopped || tok == .eof then pure st3
        else runTreeBuilder st3
    else
      let (stopped, st2) ← dispatchToken st1 tok
      if stopped || tok == .eof then pure st2
      else runTreeBuilder st2

/-! ### Frozen Public Entry Points (§5.3) -/

/-- Parse a full HTML5 document string into `Document`. -/
def parseDocument (input : String) (opts : ParseOptions := {}) :
    Except HtmlError Document := do
  let tok ← Tokenizer.State.init input .data none opts.limits
  let st0 : TBState := {
    tok := tok
    scriptingEnabled := opts.scriptingEnabled
    limits := opts.limits
  }
  let stFinal ← runTreeBuilder st0
  stFinal.freezeDocument

/-- Parse raw bytes into `Document` (strips UTF-8 BOM, replaces invalid UTF-8 sequences with `U+FFFD`,
    enforces `opts.limits.maxInputBytes`). -/
def parseDocumentBytes (bytes : ByteArray) (opts : ParseOptions := {}) :
    Except HtmlError Document := do
  let s ← Tokenizer.decodeUtf8Lossy bytes opts.limits true
  parseDocument s opts

/-- Parse an HTML5 fragment in `ctx` (WHATWG §13.4) returning top-level child `Array Node`. -/
def parseFragment (input : String) (ctx : FragmentContext := {}) (opts : ParseOptions := {}) :
    Except HtmlError (Array Node) := do
  -- §13.4 Step 4: choose initial tokenizer state from HTML context tag
  let initTokState : TokenizerState :=
    if ctx.ns != Namespace.html then .data
    else match ctx.tag with
      | "title" | "textarea" => .rcdata
      | "style" | "xmp" | "iframe" | "noembed" | "noframes" => .rawtext
      | "script" => .scriptData
      | "noscript" => if opts.scriptingEnabled then .rawtext else .data
      | "plaintext" => .plaintext
      | _ => .data
  let tok ← Tokenizer.State.init input initTokState none opts.limits
  let st0 : TBState := {
    tok := tok
    isFragment := true
    fragmentCtx := some ctx
    scriptingEnabled := opts.scriptingEnabled
    limits := opts.limits
  }
  -- §13.4 Step 5-7: create root `<html>` element (plus context element in arena for `adjustedCurrentNode`!)
  let (ctxId, st1) ← st0.createElement ctx.tag ctx.ns #[]
  let (rootHtmlId, st2) ← st1.createElement "html" .html #[]
  let st3 := st2.appendChildRaw st2.docId rootHtmlId
  let st4 := { st3 with
    openElements := #[rootHtmlId]
    fragmentCtxNode := some ctxId
    templateModes := if ctx.ns == Namespace.html && ctx.tag == "template" then #[.inTemplate] else #[]
  }
  -- §13.4 Step 11: reset insertion mode appropriately
  let st5 := st4.resetInsertionMode
  -- §13.4 Step 12: if context is `<form>`, set formElement pointer
  let st6 :=
    if ctx.ns == Namespace.html && ctx.tag == "form" then { st5 with formElement := some ctxId }
    else st5
  let stFinal ← runTreeBuilder st6
  stFinal.freezeFragment rootHtmlId

/-- ByteArray variant of `parseFragment`. -/
def parseFragmentBytes (bytes : ByteArray) (ctx : FragmentContext := {}) (opts : ParseOptions := {}) :
    Except HtmlError (Array Node) := do
  let s ← Tokenizer.decodeUtf8Lossy bytes opts.limits true
  parseFragment s ctx opts

end Html.TreeBuilder
