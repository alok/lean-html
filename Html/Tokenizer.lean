/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.Entities

namespace Html.Tokenizer

/-! ### UTF-8 Lossy Decoding & Input Preprocessing (§13.2.3.5) -/

/-- Decode raw UTF-8 bytes per WHATWG Encoding Standard:
    - Enforces `limits.maxInputBytes` (`ErrorKind.limit`).
    - Optionally strips a leading UTF-8 BOM (`EF BB BF`) when `stripBom = true`.
    - Fast-paths valid UTF-8 via `String.fromUTF8?`.
    - Replaces invalid byte sequences with `U+FFFD` using the maximal-subpart rule. -/
def decodeUtf8Lossy (bytes : ByteArray) (limits : ParseLimits) (stripBom : Bool := false) :
    Except HtmlError String := do
  if bytes.size > limits.maxInputBytes then
    throw (HtmlError.mkAt .limit {} s!"input size {bytes.size} bytes exceeds maxInputBytes ({limits.maxInputBytes})")
  let startOff : Nat :=
    if stripBom && bytes.size >= 3 && bytes.get! 0 == 0xEF && bytes.get! 1 == 0xBB && bytes.get! 2 == 0xBF then
      3
    else
      0
  let slice := if startOff == 0 then bytes else bytes.extract startOff bytes.size
  match String.fromUTF8? slice with
  | some s => return s
  | none =>
    -- Maximal-subpart UTF-8 decoder replacing invalid sequences with U+FFFD
    let n := slice.size
    let mut out := ByteArray.emptyWithCapacity n
    let mut i := 0
    let pushRepl (b : ByteArray) : ByteArray :=
      ((b.push 0xEF).push 0xBF).push 0xBD
    while i < n do
      let b0 := slice.get! i
      if b0 < 0x80 then
        out := out.push b0
        i := i + 1
      else if 0xC2 <= b0 && b0 <= 0xDF then
        if i + 1 < n then
          let b1 := slice.get! (i + 1)
          if 0x80 <= b1 && b1 <= 0xBF then
            out := (out.push b0).push b1
            i := i + 2
          else
            out := pushRepl out
            i := i + 1
        else
          out := pushRepl out
          i := i + 1
      else if 0xE0 <= b0 && b0 <= 0xEF then
        let lo1 : UInt8 := if b0 == 0xE0 then 0xA0 else 0x80
        let hi1 : UInt8 := if b0 == 0xED then 0x9F else 0xBF
        if i + 1 < n then
          let b1 := slice.get! (i + 1)
          if lo1 <= b1 && b1 <= hi1 then
            if i + 2 < n then
              let b2 := slice.get! (i + 2)
              if 0x80 <= b2 && b2 <= 0xBF then
                out := ((out.push b0).push b1).push b2
                i := i + 3
              else
                out := pushRepl out
                i := i + 2
            else
              out := pushRepl out
              i := i + 2
          else
            out := pushRepl out
            i := i + 1
        else
          out := pushRepl out
          i := i + 1
      else if 0xF0 <= b0 && b0 <= 0xF4 then
        let lo1 : UInt8 := if b0 == 0xF0 then 0x90 else 0x80
        let hi1 : UInt8 := if b0 == 0xF4 then 0x8F else 0xBF
        if i + 1 < n then
          let b1 := slice.get! (i + 1)
          if lo1 <= b1 && b1 <= hi1 then
            if i + 2 < n then
              let b2 := slice.get! (i + 2)
              if 0x80 <= b2 && b2 <= 0xBF then
                if i + 3 < n then
                  let b3 := slice.get! (i + 3)
                  if 0x80 <= b3 && b3 <= 0xBF then
                    out := (((out.push b0).push b1).push b2).push b3
                    i := i + 4
                  else
                    out := pushRepl out
                    i := i + 3
                else
                  out := pushRepl out
                  i := i + 3
              else
                out := pushRepl out
                i := i + 2
            else
              out := pushRepl out
              i := i + 2
          else
            out := pushRepl out
            i := i + 1
        else
          out := pushRepl out
          i := i + 1
      else
        out := pushRepl out
        i := i + 1
    return String.fromUTF8! out

/-- WHATWG §13.2.3.5 preprocessing: normalize `\r\n` and bare `\r` to `\n`.
    Zero-copy fast path when no `\r` is present. -/
def preprocessInput (s : String) : String :=
  if !s.contains '\r' then s
  else Id.run do
    let len := s.utf8ByteSize
    let mut out := ""
    let mut i := 0
    while i < len do
      let ch := String.Pos.Raw.get s ⟨i⟩
      if ch == '\r' then
        out := out.push '\n'
        i := i + 1
        if i < len && String.Pos.Raw.get s ⟨i⟩ == '\n' then
          i := i + 1
      else
        out := out.push ch
        i := i + ch.utf8Size
    return out

/-! ### ASCII Helpers -/

@[inline] private def isAsciiUpper (c : Char) : Bool :=
  'A' <= c && c <= 'Z'

@[inline] private def isAsciiLower (c : Char) : Bool :=
  'a' <= c && c <= 'z'

@[inline] private def isAsciiAlpha (c : Char) : Bool :=
  isAsciiUpper c || isAsciiLower c

@[inline] private def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

@[inline] private def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

@[inline] private def toAsciiLower (c : Char) : Char :=
  if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c

@[inline] private def isHtmlSpace (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\x0C' || c == ' '

@[inline] private def hexDigitVal? (c : Char) : Option Nat :=
  let v := c.toNat
  if 0x30 <= v && v <= 0x39 then some (v - 0x30)
  else if 0x41 <= v && v <= 0x46 then some (v - 0x41 + 10)
  else if 0x61 <= v && v <= 0x66 then some (v - 0x61 + 10)
  else none

/-- ASCII case-insensitive prefix check at byte offset `pos`. -/
private def startsWithAsciiCI (src : String) (len : Nat) (pos : Nat) (lit : String) : Bool := Id.run do
  let litLen := lit.utf8ByteSize
  if pos + litLen > len then return false
  for i in [:litLen] do
    let c1 := toAsciiLower (String.Pos.Raw.get src ⟨pos + i⟩)
    let c2 := toAsciiLower (String.Pos.Raw.get lit ⟨i⟩)
    if c1 != c2 then return false
  return true

/-- Exact ASCII prefix check at byte offset `pos`. -/
private def startsWithExact (src : String) (len : Nat) (pos : Nat) (lit : String) : Bool := Id.run do
  let litLen := lit.utf8ByteSize
  if pos + litLen > len then return false
  for i in [:litLen] do
    if String.Pos.Raw.get src ⟨pos + i⟩ != String.Pos.Raw.get lit ⟨i⟩ then
      return false
  return true

/-! ### WHATWG §13.2.5 Tokenizer Internal State Machine -/

inductive InternalState where
  | data
  | rcdata
  | rawtext
  | scriptData
  | plaintext
  | tagOpen
  | endTagOpen
  | tagName
  | rcdataLessThanSign
  | rcdataEndTagOpen
  | rcdataEndTagName
  | rawtextLessThanSign
  | rawtextEndTagOpen
  | rawtextEndTagName
  | scriptDataLessThanSign
  | scriptDataEndTagOpen
  | scriptDataEndTagName
  | scriptDataEscapeStart
  | scriptDataEscapeStartDash
  | scriptDataEscaped
  | scriptDataEscapedDash
  | scriptDataEscapedDashDash
  | scriptDataEscapedLessThanSign
  | scriptDataEscapedEndTagOpen
  | scriptDataEscapedEndTagName
  | scriptDataDoubleEscapeStart
  | scriptDataDoubleEscaped
  | scriptDataDoubleEscapedDash
  | scriptDataDoubleEscapedDashDash
  | scriptDataDoubleEscapedLessThanSign
  | scriptDataDoubleEscapeEnd
  | beforeAttrName
  | attrName
  | afterAttrName
  | beforeAttrValue
  | attrValueDoubleQuoted
  | attrValueSingleQuoted
  | attrValueUnquoted
  | afterAttrValueQuoted
  | selfClosingStartTag
  | bogusComment
  | markupDeclarationOpen
  | commentStart
  | commentStartDash
  | comment
  | commentLessThanSign
  | commentLessThanSignBang
  | commentLessThanSignBangDash
  | commentLessThanSignBangDashDash
  | commentEndDash
  | commentEnd
  | commentEndBang
  | doctype
  | beforeDoctypeName
  | doctypeName
  | afterDoctypeName
  | afterDoctypePublicKeyword
  | beforeDoctypePublicId
  | doctypePublicIdDoubleQuoted
  | doctypePublicIdSingleQuoted
  | afterDoctypePublicId
  | betweenDoctypePublicAndSystemIds
  | afterDoctypeSystemKeyword
  | beforeDoctypeSystemId
  | doctypeSystemIdDoubleQuoted
  | doctypeSystemIdSingleQuoted
  | afterDoctypeSystemId
  | bogusDoctype
  | cdataSection
  | cdataSectionBracket
  | cdataSectionEnd
  | charRef
  | namedCharRef
  | ambiguousAmpersand
  | numericCharRef
  | hexCharRefStart
  | decCharRefStart
  | hexCharRef
  | decCharRef
  | numericCharRefEnd
  deriving Repr, BEq, DecidableEq, Inhabited

def InternalState.ofPublic : TokenizerState → InternalState
  | .data         => .data
  | .rcdata       => .rcdata
  | .rawtext      => .rawtext
  | .scriptData   => .scriptData
  | .plaintext    => .plaintext
  | .cdataSection => .cdataSection

@[inline] private def InternalState.isInAttrValue : InternalState → Bool
  | .attrValueDoubleQuoted | .attrValueSingleQuoted | .attrValueUnquoted => true
  | _ => false

/-- Pull-driven WHATWG §13.2.5 tokenizer state (shared with `Html.TreeBuilder`). -/
structure State where
  src               : String
  len               : Nat
  pos               : Nat := 0
  mode              : InternalState := .data
  returnState       : InternalState := .data
  lastStartTag      : Option String := none
  tempBuf           : String := ""
  charRefCode       : Nat := 0
  curTagIsEnd       : Bool := false
  curTagName        : String := ""
  curTagSelfClosing : Bool := false
  curTagAttrs       : Array Attr := #[]
  curAttrActive     : Bool := false
  curAttrName       : String := ""
  curAttrVal        : String := ""
  curComment        : String := ""
  curDoctype        : DocType := {}
  pending           : Array Token := #[]
  pendingIdx        : Nat := 0
  eofEmitted        : Bool := false
  limits            : ParseLimits := {}
  deriving Inhabited

namespace State

def init (input : String) (initialState : TokenizerState := .data)
    (lastStartTag : Option String := none) (limits : ParseLimits := {}) : Except HtmlError State := do
  if input.utf8ByteSize > limits.maxInputBytes then
    throw (HtmlError.mkAt .limit {} s!"input size {input.utf8ByteSize} bytes exceeds maxInputBytes ({limits.maxInputBytes})")
  let clean := preprocessInput input
  return {
    src := clean
    len := clean.utf8ByteSize
    mode := InternalState.ofPublic initialState
    lastStartTag := lastStartTag
    limits := limits
  }

@[inline] def setMode (st : State) (m : TokenizerState) : State :=
  { st with mode := InternalState.ofPublic m }

/-- Fast-path bulk scan for plain text in `.data`, `.rcdata`, `.rawtext`, or `.scriptData` states
    when no pending tokens are queued. Stops before `<`, `\x00`, and (when `stopAtAmp = true`) `&`.
    Always returns `State` so `Tokenizer.State` remains Perceus RC-1 linear. -/
def takeTextRun (st : State) (stopAtAmp : Bool) : Option (String × Bool) × State :=
  if st.pendingIdx < st.pending.size || st.eofEmitted || st.pos >= st.len then
    (none, st)
  else
    let src := st.src
    let len := st.len
    let pos0 := st.pos
    let (pos1, hasNonSpace) := Id.run do
      let mut i := pos0
      let mut nonSpace := false
      while i < len do
        let ch := String.Pos.Raw.get src ⟨i⟩
        if ch == '<' || ch == '\x00' || (stopAtAmp && ch == '&') then
          break
        if !nonSpace && !(ch == ' ' || ch == '\n' || ch == '\t' || ch == '\x0C') then
          nonSpace := true
        i := i + ch.utf8Size
      return (i, nonSpace)
    if pos1 == pos0 then
      (none, st)
    else
      let slice := String.Pos.Raw.extract src ⟨pos0⟩ ⟨pos1⟩
      (some (slice, hasNonSpace), { st with pos := pos1 })

@[inline] private def pushTok (st : State) (tok : Token) : State :=
  let arr := st.pending
  let st' := { st with pending := #[] }
  { st' with pending := arr.push tok }

private def pushChars (st : State) (s : String) : State :=
  let arr := st.pending
  let st' := { st with pending := #[] }
  let arr' := s.foldl (fun a c => a.push (.character c)) arr
  { st' with pending := arr' }

/-- Flush `tempBuf` either into the active attribute value or as character tokens. -/
private def flushTempBuf (st : State) : State :=
  if st.returnState.isInAttrValue then
    { st with curAttrVal := st.curAttrVal ++ st.tempBuf, tempBuf := "" }
  else
    let buf := st.tempBuf
    pushChars { st with tempBuf := "" } buf

private def flushCharRefChar (st : State) (c : Char) : State :=
  if st.returnState.isInAttrValue then
    { st with curAttrVal := st.curAttrVal.push c }
  else
    pushTok st (.character c)

private def flushCharRefStr (st : State) (s : String) : State :=
  if st.returnState.isInAttrValue then
    { st with curAttrVal := st.curAttrVal ++ s }
  else
    pushChars st s

private def hasAttrName (attrs : Array Attr) (name : String) : Bool := Id.run do
  for a in attrs do
    if a.name == name then return true
  return false

/-- Commit the currently open attribute to `curTagAttrs` (first occurrence wins; enforces `maxAttributesPerElement`). -/
private def finishAttr (st : State) : Except HtmlError State := do
  if !st.curAttrActive then return st
  -- End tags ignore attributes per WHATWG §13.2.5
  if st.curTagIsEnd then
    return { st with curAttrActive := false, curAttrName := "", curAttrVal := "" }
  if hasAttrName st.curTagAttrs st.curAttrName then
    return { st with curAttrActive := false, curAttrName := "", curAttrVal := "" }
  if st.curTagAttrs.size >= st.limits.maxAttributesPerElement then
    throw (HtmlError.mkAt .limit { offset := st.pos }
      s!"attribute count exceeds maxAttributesPerElement ({st.limits.maxAttributesPerElement})")
  let attrs := st.curTagAttrs
  let st' := { st with curTagAttrs := #[], curAttrActive := false, curAttrName := "", curAttrVal := "" }
  return { st' with curTagAttrs := attrs.push { name := st.curAttrName, value := st.curAttrVal } }

private def emitCurrentTag (st : State) : Except HtmlError State := do
  let st ← finishAttr st
  if st.curTagIsEnd then
    let tok := Token.endTag st.curTagName
    return pushTok { st with curTagName := "", curTagAttrs := #[], curTagSelfClosing := false } tok
  else
    let name := st.curTagName
    let tok := Token.startTag name st.curTagAttrs st.curTagSelfClosing
    return pushTok { st with
      lastStartTag := some name
      curTagName := ""
      curTagAttrs := #[]
      curTagSelfClosing := false
    } tok

@[inline] private def isAppropriateEndTag (st : State) : Bool :=
  match st.lastStartTag with
  | some lst => st.curTagName == lst
  | none => false

@[inline] private def peek? (st : State) : Option Char :=
  if st.pos < st.len then some (String.Pos.Raw.get st.src ⟨st.pos⟩) else none

@[inline] private def adv (st : State) (c : Char) : State :=
  { st with pos := st.pos + c.utf8Size }

@[inline] private def startTagToken (st : State) (isEnd : Bool) (initName : String := "") : State :=
  { st with
    curTagIsEnd := isEnd
    curTagName := initName
    curTagSelfClosing := false
    curTagAttrs := #[]
    curAttrActive := false
    curAttrName := ""
    curAttrVal := ""
  }

@[inline] private def startNewAttr (st : State) (initName : String := "") : Except HtmlError State := do
  let st ← finishAttr st
  return { st with curAttrActive := true, curAttrName := initName, curAttrVal := "" }

end State

/-- Advance the tokenizer until the next `Token` is ready (returns `Token.eof` at end of stream).
    `allowCdata` must be `true` iff the TreeBuilder's adjusted current node is NOT in the HTML namespace. -/
def nextToken (stInit : State) (allowCdata : Bool := false) : Except HtmlError (Token × State) := do
  let mut st := stInit
  while true do
    -- Drain any queued token first
    if st.pendingIdx < st.pending.size then
      let tok := st.pending[st.pendingIdx]!
      let nextIdx := st.pendingIdx + 1
      if nextIdx >= st.pending.size then
        st := { st with pending := #[], pendingIdx := 0 }
      else
        st := { st with pendingIdx := nextIdx }
      return (tok, st)
    if st.eofEmitted then
      return (.eof, st)

    match st.mode with
    | .data =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '&' =>
        st := { st.adv '&' with returnState := .data, mode := .charRef }
      | some '<' =>
        st := { st.adv '<' with mode := .tagOpen }
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .rcdata =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '&' =>
        st := { st.adv '&' with returnState := .rcdata, mode := .charRef }
      | some '<' =>
        st := { st.adv '<' with mode := .rcdataLessThanSign }
      | some '\x00' =>
        st := st.adv '\x00'
        return (.character '\uFFFD', st)
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .rawtext =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '<' =>
        st := { st.adv '<' with mode := .rawtextLessThanSign }
      | some '\x00' =>
        st := st.adv '\x00'
        return (.character '\uFFFD', st)
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .scriptData =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '<' =>
        st := { st.adv '<' with mode := .scriptDataLessThanSign }
      | some '\x00' =>
        st := st.adv '\x00'
        return (.character '\uFFFD', st)
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .plaintext =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '\x00' =>
        st := st.adv '\x00'
        return (.character '\uFFFD', st)
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .tagOpen =>
      match st.peek? with
      | some '!' =>
        st := { st.adv '!' with mode := .markupDeclarationOpen }
      | some '/' =>
        st := { st.adv '/' with mode := .endTagOpen }
      | some ch =>
        if isAsciiAlpha ch then
          st := { st.startTagToken false with mode := .tagName }
        else if ch == '?' then
          st := { st with curComment := "", mode := .bogusComment }
        else
          st := st.pushTok (.character '<')
          st := { st with mode := .data }
      | none =>
        st := st.pushTok (.character '<')
        st := { st with eofEmitted := true }
        st := st.pushTok .eof

    | .endTagOpen =>
      match st.peek? with
      | some ch =>
        if isAsciiAlpha ch then
          st := { st.startTagToken true with mode := .tagName }
        else if ch == '>' then
          st := { st.adv '>' with mode := .data }
        else
          st := { st with curComment := "", mode := .bogusComment }
      | none =>
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := { st with eofEmitted := true }
        st := st.pushTok .eof

    | .tagName =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .beforeAttrName }
        else if ch == '/' then
          st := { st.adv '/' with mode := .selfClosingStartTag }
        else if ch == '>' then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else if ch == '\x00' then
          st := { st.adv '\x00' with curTagName := st.curTagName.push '\uFFFD' }
        else
          st := { st.adv ch with curTagName := st.curTagName.push (toAsciiLower ch) }

    | .rcdataLessThanSign =>
      match st.peek? with
      | some '/' =>
        st := { st.adv '/' with tempBuf := "", mode := .rcdataEndTagOpen }
      | _ =>
        st := st.pushTok (.character '<')
        st := { st with mode := .rcdata }

    | .rcdataEndTagOpen =>
      match st.peek? with
      | some ch =>
        if isAsciiAlpha ch then
          st := { st.startTagToken true with mode := .rcdataEndTagName }
        else
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := { st with mode := .rcdata }
      | none =>
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := { st with mode := .rcdata }

    | .rcdataEndTagName =>
      match st.peek? with
      | some ch =>
        if isHtmlSpace ch && st.isAppropriateEndTag then
          st := { st.adv ch with mode := .beforeAttrName }
        else if ch == '/' && st.isAppropriateEndTag then
          st := { st.adv '/' with mode := .selfClosingStartTag }
        else if ch == '>' && st.isAppropriateEndTag then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else if isAsciiAlpha ch then
          st := { st.adv ch with
            curTagName := st.curTagName.push (toAsciiLower ch)
            tempBuf := st.tempBuf.push ch }
        else
          let tb := st.tempBuf
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := st.pushChars tb
          st := { st with tempBuf := "", mode := .rcdata }
      | none =>
        let tb := st.tempBuf
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := st.pushChars tb
        st := { st with tempBuf := "", mode := .rcdata }

    | .rawtextLessThanSign =>
      match st.peek? with
      | some '/' =>
        st := { st.adv '/' with tempBuf := "", mode := .rawtextEndTagOpen }
      | _ =>
        st := st.pushTok (.character '<')
        st := { st with mode := .rawtext }

    | .rawtextEndTagOpen =>
      match st.peek? with
      | some ch =>
        if isAsciiAlpha ch then
          st := { st.startTagToken true with mode := .rawtextEndTagName }
        else
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := { st with mode := .rawtext }
      | none =>
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := { st with mode := .rawtext }

    | .rawtextEndTagName =>
      match st.peek? with
      | some ch =>
        if isHtmlSpace ch && st.isAppropriateEndTag then
          st := { st.adv ch with mode := .beforeAttrName }
        else if ch == '/' && st.isAppropriateEndTag then
          st := { st.adv '/' with mode := .selfClosingStartTag }
        else if ch == '>' && st.isAppropriateEndTag then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else if isAsciiAlpha ch then
          st := { st.adv ch with
            curTagName := st.curTagName.push (toAsciiLower ch)
            tempBuf := st.tempBuf.push ch }
        else
          let tb := st.tempBuf
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := st.pushChars tb
          st := { st with tempBuf := "", mode := .rawtext }
      | none =>
        let tb := st.tempBuf
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := st.pushChars tb
        st := { st with tempBuf := "", mode := .rawtext }

    | .scriptDataLessThanSign =>
      match st.peek? with
      | some '/' =>
        st := { st.adv '/' with tempBuf := "", mode := .scriptDataEndTagOpen }
      | some '!' =>
        st := (st.adv '!').pushTok (.character '<')
        st := st.pushTok (.character '!')
        st := { st with mode := .scriptDataEscapeStart }
      | _ =>
        st := st.pushTok (.character '<')
        st := { st with mode := .scriptData }

    | .scriptDataEndTagOpen =>
      match st.peek? with
      | some ch =>
        if isAsciiAlpha ch then
          st := { st.startTagToken true with mode := .scriptDataEndTagName }
        else
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := { st with mode := .scriptData }
      | none =>
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := { st with mode := .scriptData }

    | .scriptDataEndTagName =>
      match st.peek? with
      | some ch =>
        if isHtmlSpace ch && st.isAppropriateEndTag then
          st := { st.adv ch with mode := .beforeAttrName }
        else if ch == '/' && st.isAppropriateEndTag then
          st := { st.adv '/' with mode := .selfClosingStartTag }
        else if ch == '>' && st.isAppropriateEndTag then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else if isAsciiAlpha ch then
          st := { st.adv ch with
            curTagName := st.curTagName.push (toAsciiLower ch)
            tempBuf := st.tempBuf.push ch }
        else
          let tb := st.tempBuf
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := st.pushChars tb
          st := { st with tempBuf := "", mode := .scriptData }
      | none =>
        let tb := st.tempBuf
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := st.pushChars tb
        st := { st with tempBuf := "", mode := .scriptData }

    | .scriptDataEscapeStart =>
      match st.peek? with
      | some '-' =>
        st := (st.adv '-').pushTok (.character '-')
        st := { st with mode := .scriptDataEscapeStartDash }
      | _ =>
        st := { st with mode := .scriptData }

    | .scriptDataEscapeStartDash =>
      match st.peek? with
      | some '-' =>
        st := (st.adv '-').pushTok (.character '-')
        st := { st with mode := .scriptDataEscapedDashDash }
      | _ =>
        st := { st with mode := .scriptData }

    | .scriptDataEscaped =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '-' =>
        st := (st.adv '-').pushTok (.character '-')
        st := { st with mode := .scriptDataEscapedDash }
      | some '<' =>
        st := { st.adv '<' with mode := .scriptDataEscapedLessThanSign }
      | some '\x00' =>
        st := st.adv '\x00'
        return (.character '\uFFFD', st)
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .scriptDataEscapedDash =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '-' =>
        st := (st.adv '-').pushTok (.character '-')
        st := { st with mode := .scriptDataEscapedDashDash }
      | some '<' =>
        st := { st.adv '<' with mode := .scriptDataEscapedLessThanSign }
      | some '\x00' =>
        st := (st.adv '\x00').pushTok (.character '\uFFFD')
        st := { st with mode := .scriptDataEscaped }
      | some ch =>
        st := (st.adv ch).pushTok (.character ch)
        st := { st with mode := .scriptDataEscaped }

    | .scriptDataEscapedDashDash =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '-' =>
        st := st.adv '-'
        return (.character '-', st)
      | some '<' =>
        st := { st.adv '<' with mode := .scriptDataEscapedLessThanSign }
      | some '>' =>
        st := (st.adv '>').pushTok (.character '>')
        st := { st with mode := .scriptData }
      | some '\x00' =>
        st := (st.adv '\x00').pushTok (.character '\uFFFD')
        st := { st with mode := .scriptDataEscaped }
      | some ch =>
        st := (st.adv ch).pushTok (.character ch)
        st := { st with mode := .scriptDataEscaped }

    | .scriptDataEscapedLessThanSign =>
      match st.peek? with
      | some '/' =>
        st := { st.adv '/' with tempBuf := "", mode := .scriptDataEscapedEndTagOpen }
      | some ch =>
        if isAsciiAlpha ch then
          st := st.pushTok (.character '<')
          st := { st with tempBuf := "", mode := .scriptDataDoubleEscapeStart }
        else
          st := st.pushTok (.character '<')
          st := { st with mode := .scriptDataEscaped }
      | none =>
        st := st.pushTok (.character '<')
        st := { st with mode := .scriptDataEscaped }

    | .scriptDataEscapedEndTagOpen =>
      match st.peek? with
      | some ch =>
        if isAsciiAlpha ch then
          st := { st.startTagToken true with mode := .scriptDataEscapedEndTagName }
        else
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := { st with mode := .scriptDataEscaped }
      | none =>
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := { st with mode := .scriptDataEscaped }

    | .scriptDataEscapedEndTagName =>
      match st.peek? with
      | some ch =>
        if isHtmlSpace ch && st.isAppropriateEndTag then
          st := { st.adv ch with mode := .beforeAttrName }
        else if ch == '/' && st.isAppropriateEndTag then
          st := { st.adv '/' with mode := .selfClosingStartTag }
        else if ch == '>' && st.isAppropriateEndTag then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else if isAsciiAlpha ch then
          st := { st.adv ch with
            curTagName := st.curTagName.push (toAsciiLower ch)
            tempBuf := st.tempBuf.push ch }
        else
          let tb := st.tempBuf
          st := st.pushTok (.character '<')
          st := st.pushTok (.character '/')
          st := st.pushChars tb
          st := { st with tempBuf := "", mode := .scriptDataEscaped }
      | none =>
        let tb := st.tempBuf
        st := st.pushTok (.character '<')
        st := st.pushTok (.character '/')
        st := st.pushChars tb
        st := { st with tempBuf := "", mode := .scriptDataEscaped }

    | .scriptDataDoubleEscapeStart =>
      match st.peek? with
      | some ch =>
        if isHtmlSpace ch || ch == '/' || ch == '>' then
          let nxt := if st.tempBuf == "script" then InternalState.scriptDataDoubleEscaped else .scriptDataEscaped
          st := (st.adv ch).pushTok (.character ch)
          st := { st with mode := nxt }
        else if isAsciiAlpha ch then
          st := (st.adv ch).pushTok (.character ch)
          st := { st with tempBuf := st.tempBuf.push (toAsciiLower ch) }
        else
          st := { st with mode := .scriptDataEscaped }
      | none =>
        st := { st with mode := .scriptDataEscaped }

    | .scriptDataDoubleEscaped =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '-' =>
        st := (st.adv '-').pushTok (.character '-')
        st := { st with mode := .scriptDataDoubleEscapedDash }
      | some '<' =>
        st := (st.adv '<').pushTok (.character '<')
        st := { st with mode := .scriptDataDoubleEscapedLessThanSign }
      | some '\x00' =>
        st := st.adv '\x00'
        return (.character '\uFFFD', st)
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .scriptDataDoubleEscapedDash =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '-' =>
        st := (st.adv '-').pushTok (.character '-')
        st := { st with mode := .scriptDataDoubleEscapedDashDash }
      | some '<' =>
        st := (st.adv '<').pushTok (.character '<')
        st := { st with mode := .scriptDataDoubleEscapedLessThanSign }
      | some '\x00' =>
        st := (st.adv '\x00').pushTok (.character '\uFFFD')
        st := { st with mode := .scriptDataDoubleEscaped }
      | some ch =>
        st := (st.adv ch).pushTok (.character ch)
        st := { st with mode := .scriptDataDoubleEscaped }

    | .scriptDataDoubleEscapedDashDash =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '-' =>
        st := st.adv '-'
        return (.character '-', st)
      | some '<' =>
        st := (st.adv '<').pushTok (.character '<')
        st := { st with mode := .scriptDataDoubleEscapedLessThanSign }
      | some '>' =>
        st := (st.adv '>').pushTok (.character '>')
        st := { st with mode := .scriptData }
      | some '\x00' =>
        st := (st.adv '\x00').pushTok (.character '\uFFFD')
        st := { st with mode := .scriptDataDoubleEscaped }
      | some ch =>
        st := (st.adv ch).pushTok (.character ch)
        st := { st with mode := .scriptDataDoubleEscaped }

    | .scriptDataDoubleEscapedLessThanSign =>
      match st.peek? with
      | some '/' =>
        st := (st.adv '/').pushTok (.character '/')
        st := { st with tempBuf := "", mode := .scriptDataDoubleEscapeEnd }
      | _ =>
        st := { st with mode := .scriptDataDoubleEscaped }

    | .scriptDataDoubleEscapeEnd =>
      match st.peek? with
      | some ch =>
        if isHtmlSpace ch || ch == '/' || ch == '>' then
          let nxt := if st.tempBuf == "script" then InternalState.scriptDataEscaped else .scriptDataDoubleEscaped
          st := (st.adv ch).pushTok (.character ch)
          st := { st with mode := nxt }
        else if isAsciiAlpha ch then
          st := (st.adv ch).pushTok (.character ch)
          st := { st with tempBuf := st.tempBuf.push (toAsciiLower ch) }
        else
          st := { st with mode := .scriptDataDoubleEscaped }
      | none =>
        st := { st with mode := .scriptDataDoubleEscaped }

    | .beforeAttrName =>
      match st.peek? with
      | none =>
        st := { st with mode := .afterAttrName }
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '/' || ch == '>' then
          st := { st with mode := .afterAttrName }
        else if ch == '=' then
          st ← (st.adv '=').startNewAttr "="
          st := { st with mode := .attrName }
        else
          st ← st.startNewAttr ""
          st := { st with mode := .attrName }

    | .attrName =>
      match st.peek? with
      | none =>
        st := { st with mode := .afterAttrName }
      | some ch =>
        if isHtmlSpace ch || ch == '/' || ch == '>' then
          st := { st with mode := .afterAttrName }
        else if ch == '=' then
          st := { st.adv '=' with mode := .beforeAttrValue }
        else if ch == '\x00' then
          st := { st.adv '\x00' with curAttrName := st.curAttrName.push '\uFFFD' }
        else
          st := { st.adv ch with curAttrName := st.curAttrName.push (toAsciiLower ch) }

    | .afterAttrName =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '/' then
          st := { st.adv '/' with mode := .selfClosingStartTag }
        else if ch == '=' then
          st := { st.adv '=' with mode := .beforeAttrValue }
        else if ch == '>' then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else
          st ← st.startNewAttr ""
          st := { st with mode := .attrName }

    | .beforeAttrValue =>
      match st.peek? with
      | none =>
        st := { st with mode := .attrValueUnquoted }
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '"' then
          st := { st.adv '"' with mode := .attrValueDoubleQuoted }
        else if ch == '\'' then
          st := { st.adv '\'' with mode := .attrValueSingleQuoted }
        else if ch == '>' then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else
          st := { st with mode := .attrValueUnquoted }

    | .attrValueDoubleQuoted =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '"' =>
        st := { st.adv '"' with mode := .afterAttrValueQuoted }
      | some '&' =>
        st := { st.adv '&' with returnState := .attrValueDoubleQuoted, mode := .charRef }
      | some '\x00' =>
        st := { st.adv '\x00' with curAttrVal := st.curAttrVal.push '\uFFFD' }
      | some ch =>
        st := { st.adv ch with curAttrVal := st.curAttrVal.push ch }

    | .attrValueSingleQuoted =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '\'' =>
        st := { st.adv '\'' with mode := .afterAttrValueQuoted }
      | some '&' =>
        st := { st.adv '&' with returnState := .attrValueSingleQuoted, mode := .charRef }
      | some '\x00' =>
        st := { st.adv '\x00' with curAttrVal := st.curAttrVal.push '\uFFFD' }
      | some ch =>
        st := { st.adv ch with curAttrVal := st.curAttrVal.push ch }

    | .attrValueUnquoted =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .beforeAttrName }
        else if ch == '&' then
          st := { st.adv '&' with returnState := .attrValueUnquoted, mode := .charRef }
        else if ch == '>' then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else if ch == '\x00' then
          st := { st.adv '\x00' with curAttrVal := st.curAttrVal.push '\uFFFD' }
        else
          st := { st.adv ch with curAttrVal := st.curAttrVal.push ch }

    | .afterAttrValueQuoted =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .beforeAttrName }
        else if ch == '/' then
          st := { st.adv '/' with mode := .selfClosingStartTag }
        else if ch == '>' then
          st ← (st.adv '>').emitCurrentTag
          st := { st with mode := .data }
        else
          st := { st with mode := .beforeAttrName }

    | .selfClosingStartTag =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some '>' =>
        st := { st.adv '>' with curTagSelfClosing := true }
        st ← st.emitCurrentTag
        st := { st with mode := .data }
      | some _ =>
        st := { st with mode := .beforeAttrName }

    | .bogusComment =>
      match st.peek? with
      | none =>
        st := st.pushTok (.comment st.curComment)
        st := { st with curComment := "", eofEmitted := true }
        st := st.pushTok .eof
      | some '>' =>
        st := (st.adv '>').pushTok (.comment st.curComment)
        st := { st with curComment := "", mode := .data }
      | some '\x00' =>
        st := { st.adv '\x00' with curComment := st.curComment.push '\uFFFD' }
      | some ch =>
        st := { st.adv ch with curComment := st.curComment.push ch }

    | .markupDeclarationOpen =>
      if startsWithExact st.src st.len st.pos "--" then
        st := { st with pos := st.pos + 2, curComment := "", mode := .commentStart }
      else if startsWithAsciiCI st.src st.len st.pos "DOCTYPE" then
        st := { st with pos := st.pos + 7, mode := .doctype }
      else if startsWithExact st.src st.len st.pos "[CDATA[" then
        if allowCdata then
          st := { st with pos := st.pos + 7, mode := .cdataSection }
        else
          st := { st with pos := st.pos + 7, curComment := "[CDATA[", mode := .bogusComment }
      else
        st := { st with curComment := "", mode := .bogusComment }

    | .commentStart =>
      match st.peek? with
      | some '-' =>
        st := { st.adv '-' with mode := .commentStartDash }
      | some '>' =>
        st := (st.adv '>').pushTok (.comment st.curComment)
        st := { st with curComment := "", mode := .data }
      | _ =>
        st := { st with mode := .comment }

    | .commentStartDash =>
      match st.peek? with
      | some '-' =>
        st := { st.adv '-' with mode := .commentEnd }
      | some '>' =>
        st := (st.adv '>').pushTok (.comment st.curComment)
        st := { st with curComment := "", mode := .data }
      | none =>
        st := st.pushTok (.comment st.curComment)
        st := { st with curComment := "", eofEmitted := true }
        st := st.pushTok .eof
      | some _ =>
        st := { st with curComment := st.curComment.push '-', mode := .comment }

    | .comment =>
      match st.peek? with
      | some '<' =>
        st := { st.adv '<' with curComment := st.curComment.push '<', mode := .commentLessThanSign }
      | some '-' =>
        st := { st.adv '-' with mode := .commentEndDash }
      | some '\x00' =>
        st := { st.adv '\x00' with curComment := st.curComment.push '\uFFFD' }
      | none =>
        st := st.pushTok (.comment st.curComment)
        st := { st with curComment := "", eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        st := { st.adv ch with curComment := st.curComment.push ch }

    | .commentLessThanSign =>
      match st.peek? with
      | some '!' =>
        st := { st.adv '!' with curComment := st.curComment.push '!', mode := .commentLessThanSignBang }
      | some '<' =>
        st := { st.adv '<' with curComment := st.curComment.push '<' }
      | _ =>
        st := { st with mode := .comment }

    | .commentLessThanSignBang =>
      match st.peek? with
      | some '-' =>
        st := { st.adv '-' with mode := .commentLessThanSignBangDash }
      | _ =>
        st := { st with mode := .comment }

    | .commentLessThanSignBangDash =>
      match st.peek? with
      | some '-' =>
        st := { st.adv '-' with mode := .commentLessThanSignBangDashDash }
      | _ =>
        st := { st with mode := .commentEndDash }

    | .commentLessThanSignBangDashDash =>
      match st.peek? with
      | some '>' | none =>
        st := { st with mode := .commentEnd }
      | _ =>
        st := { st with mode := .commentEnd }

    | .commentEndDash =>
      match st.peek? with
      | some '-' =>
        st := { st.adv '-' with mode := .commentEnd }
      | none =>
        st := st.pushTok (.comment st.curComment)
        st := { st with curComment := "", eofEmitted := true }
        st := st.pushTok .eof
      | some _ =>
        st := { st with curComment := st.curComment.push '-', mode := .comment }

    | .commentEnd =>
      match st.peek? with
      | some '>' =>
        st := (st.adv '>').pushTok (.comment st.curComment)
        st := { st with curComment := "", mode := .data }
      | some '!' =>
        st := { st.adv '!' with mode := .commentEndBang }
      | some '-' =>
        st := { st.adv '-' with curComment := st.curComment.push '-' }
      | none =>
        st := st.pushTok (.comment st.curComment)
        st := { st with curComment := "", eofEmitted := true }
        st := st.pushTok .eof
      | some _ =>
        st := { st with curComment := st.curComment ++ "--", mode := .comment }

    | .commentEndBang =>
      match st.peek? with
      | some '-' =>
        st := { st.adv '-' with curComment := st.curComment ++ "--!", mode := .commentEndDash }
      | some '>' =>
        st := (st.adv '>').pushTok (.comment st.curComment)
        st := { st with curComment := "", mode := .data }
      | none =>
        st := st.pushTok (.comment st.curComment)
        st := { st with curComment := "", eofEmitted := true }
        st := st.pushTok .eof
      | some _ =>
        st := { st with curComment := st.curComment ++ "--!", mode := .comment }

    | .doctype =>
      match st.peek? with
      | none =>
        st := st.pushTok (.doctype { forceQuirks := true })
        st := { st with eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .beforeDoctypeName }
        else if ch == '>' then
          st := { st with mode := .beforeDoctypeName }
        else
          st := { st with mode := .beforeDoctypeName }

    | .beforeDoctypeName =>
      match st.peek? with
      | none =>
        st := st.pushTok (.doctype { forceQuirks := true })
        st := { st with eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '\x00' then
          st := { st.adv '\x00' with curDoctype := { name := some "\uFFFD" }, mode := .doctypeName }
        else if ch == '>' then
          st := (st.adv '>').pushTok (.doctype { forceQuirks := true })
          st := { st with mode := .data }
        else
          st := { st.adv ch with curDoctype := { name := some (String.singleton (toAsciiLower ch)) }, mode := .doctypeName }

    | .doctypeName =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .afterDoctypeName }
        else if ch == '>' then
          let dt := st.curDoctype
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else if ch == '\x00' then
          let nm := (st.curDoctype.name.getD "").push '\uFFFD'
          st := { st.adv '\x00' with curDoctype := { st.curDoctype with name := some nm } }
        else
          let nm := (st.curDoctype.name.getD "").push (toAsciiLower ch)
          st := { st.adv ch with curDoctype := { st.curDoctype with name := some nm } }

    | .afterDoctypeName =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '>' then
          let dt := st.curDoctype
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else if startsWithAsciiCI st.src st.len st.pos "PUBLIC" then
          st := { st with pos := st.pos + 6, mode := .afterDoctypePublicKeyword }
        else if startsWithAsciiCI st.src st.len st.pos "SYSTEM" then
          st := { st with pos := st.pos + 6, mode := .afterDoctypeSystemKeyword }
        else
          st := { st with curDoctype := { st.curDoctype with forceQuirks := true }, mode := .bogusDoctype }

    | .afterDoctypePublicKeyword =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .beforeDoctypePublicId }
        else if ch == '"' then
          st := { st.adv '"' with curDoctype := { st.curDoctype with publicId := some "" }, mode := .doctypePublicIdDoubleQuoted }
        else if ch == '\'' then
          st := { st.adv '\'' with curDoctype := { st.curDoctype with publicId := some "" }, mode := .doctypePublicIdSingleQuoted }
        else if ch == '>' then
          let dt := { st.curDoctype with forceQuirks := true }
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else
          st := { st with curDoctype := { st.curDoctype with forceQuirks := true }, mode := .bogusDoctype }

    | .beforeDoctypePublicId =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '"' then
          st := { st.adv '"' with curDoctype := { st.curDoctype with publicId := some "" }, mode := .doctypePublicIdDoubleQuoted }
        else if ch == '\'' then
          st := { st.adv '\'' with curDoctype := { st.curDoctype with publicId := some "" }, mode := .doctypePublicIdSingleQuoted }
        else if ch == '>' then
          let dt := { st.curDoctype with forceQuirks := true }
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else
          st := { st with curDoctype := { st.curDoctype with forceQuirks := true }, mode := .bogusDoctype }

    | .doctypePublicIdDoubleQuoted =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some '"' =>
        st := { st.adv '"' with mode := .afterDoctypePublicId }
      | some '\x00' =>
        let pid := (st.curDoctype.publicId.getD "").push '\uFFFD'
        st := { st.adv '\x00' with curDoctype := { st.curDoctype with publicId := some pid } }
      | some '>' =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := (st.adv '>').pushTok (.doctype dt)
        st := { st with curDoctype := {}, mode := .data }
      | some ch =>
        let pid := (st.curDoctype.publicId.getD "").push ch
        st := { st.adv ch with curDoctype := { st.curDoctype with publicId := some pid } }

    | .doctypePublicIdSingleQuoted =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some '\'' =>
        st := { st.adv '\'' with mode := .afterDoctypePublicId }
      | some '\x00' =>
        let pid := (st.curDoctype.publicId.getD "").push '\uFFFD'
        st := { st.adv '\x00' with curDoctype := { st.curDoctype with publicId := some pid } }
      | some '>' =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := (st.adv '>').pushTok (.doctype dt)
        st := { st with curDoctype := {}, mode := .data }
      | some ch =>
        let pid := (st.curDoctype.publicId.getD "").push ch
        st := { st.adv ch with curDoctype := { st.curDoctype with publicId := some pid } }

    | .afterDoctypePublicId =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .betweenDoctypePublicAndSystemIds }
        else if ch == '>' then
          let dt := st.curDoctype
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else if ch == '"' then
          st := { st.adv '"' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdDoubleQuoted }
        else if ch == '\'' then
          st := { st.adv '\'' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdSingleQuoted }
        else
          st := { st with curDoctype := { st.curDoctype with forceQuirks := true }, mode := .bogusDoctype }

    | .betweenDoctypePublicAndSystemIds =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '>' then
          let dt := st.curDoctype
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else if ch == '"' then
          st := { st.adv '"' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdDoubleQuoted }
        else if ch == '\'' then
          st := { st.adv '\'' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdSingleQuoted }
        else
          st := { st with curDoctype := { st.curDoctype with forceQuirks := true }, mode := .bogusDoctype }

    | .afterDoctypeSystemKeyword =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := { st.adv ch with mode := .beforeDoctypeSystemId }
        else if ch == '"' then
          st := { st.adv '"' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdDoubleQuoted }
        else if ch == '\'' then
          st := { st.adv '\'' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdSingleQuoted }
        else if ch == '>' then
          let dt := { st.curDoctype with forceQuirks := true }
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else
          st := { st with curDoctype := { st.curDoctype with forceQuirks := true }, mode := .bogusDoctype }

    | .beforeDoctypeSystemId =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '"' then
          st := { st.adv '"' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdDoubleQuoted }
        else if ch == '\'' then
          st := { st.adv '\'' with curDoctype := { st.curDoctype with systemId := some "" }, mode := .doctypeSystemIdSingleQuoted }
        else if ch == '>' then
          let dt := { st.curDoctype with forceQuirks := true }
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else
          st := { st with curDoctype := { st.curDoctype with forceQuirks := true }, mode := .bogusDoctype }

    | .doctypeSystemIdDoubleQuoted =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some '"' =>
        st := { st.adv '"' with mode := .afterDoctypeSystemId }
      | some '\x00' =>
        let sid := (st.curDoctype.systemId.getD "").push '\uFFFD'
        st := { st.adv '\x00' with curDoctype := { st.curDoctype with systemId := some sid } }
      | some '>' =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := (st.adv '>').pushTok (.doctype dt)
        st := { st with curDoctype := {}, mode := .data }
      | some ch =>
        let sid := (st.curDoctype.systemId.getD "").push ch
        st := { st.adv ch with curDoctype := { st.curDoctype with systemId := some sid } }

    | .doctypeSystemIdSingleQuoted =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some '\'' =>
        st := { st.adv '\'' with mode := .afterDoctypeSystemId }
      | some '\x00' =>
        let sid := (st.curDoctype.systemId.getD "").push '\uFFFD'
        st := { st.adv '\x00' with curDoctype := { st.curDoctype with systemId := some sid } }
      | some '>' =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := (st.adv '>').pushTok (.doctype dt)
        st := { st with curDoctype := {}, mode := .data }
      | some ch =>
        let sid := (st.curDoctype.systemId.getD "").push ch
        st := { st.adv ch with curDoctype := { st.curDoctype with systemId := some sid } }

    | .afterDoctypeSystemId =>
      match st.peek? with
      | none =>
        let dt := { st.curDoctype with forceQuirks := true }
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some ch =>
        if isHtmlSpace ch then
          st := st.adv ch
        else if ch == '>' then
          let dt := st.curDoctype
          st := (st.adv '>').pushTok (.doctype dt)
          st := { st with curDoctype := {}, mode := .data }
        else
          -- NOTE: Per WHATWG §13.2.5.66, bogus doctype from `afterDoctypeSystemId` does NOT set `forceQuirks`!
          st := { st with mode := .bogusDoctype }

    | .bogusDoctype =>
      match st.peek? with
      | none =>
        let dt := st.curDoctype
        st := st.pushTok (.doctype dt)
        st := { st with curDoctype := {}, eofEmitted := true }
        st := st.pushTok .eof
      | some '>' =>
        let dt := st.curDoctype
        st := (st.adv '>').pushTok (.doctype dt)
        st := { st with curDoctype := {}, mode := .data }
      | some ch =>
        st := st.adv ch

    | .cdataSection =>
      match st.peek? with
      | none =>
        st := { st with eofEmitted := true }
        return (.eof, st)
      | some ']' =>
        st := { st.adv ']' with mode := .cdataSectionBracket }
      | some ch =>
        st := st.adv ch
        return (.character ch, st)

    | .cdataSectionBracket =>
      match st.peek? with
      | some ']' =>
        st := { st.adv ']' with mode := .cdataSectionEnd }
      | _ =>
        st := st.pushTok (.character ']')
        st := { st with mode := .cdataSection }

    | .cdataSectionEnd =>
      match st.peek? with
      | some ']' =>
        st := st.adv ']'
        return (.character ']', st)
      | some '>' =>
        st := { st.adv '>' with mode := .data }
      | _ =>
        st := st.pushTok (.character ']')
        st := st.pushTok (.character ']')
        st := { st with mode := .cdataSection }

    | .charRef =>
      st := { st with tempBuf := "&" }
      match st.peek? with
      | some '#' =>
        st := { st.adv '#' with tempBuf := "&#", mode := .numericCharRef }
      | some ch =>
        if isAsciiAlnum ch then
          st := { st with mode := .namedCharRef }
        else
          st := st.flushTempBuf
          st := { st with mode := st.returnState }
      | none =>
        st := st.flushTempBuf
        st := { st with mode := st.returnState }

    | .namedCharRef =>
      let inAttr := st.returnState.isInAttrValue
      match Entities.matchNamed? st.src ⟨st.pos⟩ inAttr with
      | some (decoded, consumed, _) =>
        st := { st with pos := st.pos + consumed, tempBuf := "" }
        st := st.flushCharRefStr decoded
        st := { st with mode := st.returnState }
      | none =>
        st := st.flushTempBuf
        st := { st with mode := .ambiguousAmpersand }

    | .ambiguousAmpersand =>
      match st.peek? with
      | some ch =>
        if isAsciiAlnum ch then
          st := (st.adv ch).flushCharRefChar ch
        else
          st := { st with mode := st.returnState }
      | none =>
        st := { st with mode := st.returnState }

    | .numericCharRef =>
      st := { st with charRefCode := 0 }
      match st.peek? with
      | some 'x' =>
        st := { st.adv 'x' with tempBuf := st.tempBuf.push 'x', mode := .hexCharRefStart }
      | some 'X' =>
        st := { st.adv 'X' with tempBuf := st.tempBuf.push 'X', mode := .hexCharRefStart }
      | _ =>
        st := { st with mode := .decCharRefStart }

    | .hexCharRefStart =>
      match st.peek? with
      | some ch =>
        if (hexDigitVal? ch).isSome then
          st := { st with mode := .hexCharRef }
        else
          st := st.flushTempBuf
          st := { st with mode := st.returnState }
      | none =>
        st := st.flushTempBuf
        st := { st with mode := st.returnState }

    | .decCharRefStart =>
      match st.peek? with
      | some ch =>
        if isAsciiDigit ch then
          st := { st with mode := .decCharRef }
        else
          st := st.flushTempBuf
          st := { st with mode := st.returnState }
      | none =>
        st := st.flushTempBuf
        st := { st with mode := st.returnState }

    | .hexCharRef =>
      match st.peek? with
      | some ch =>
        match hexDigitVal? ch with
        | some d =>
          let nextCode :=
            if st.charRefCode > 0x10FFFF then 0x110000
            else st.charRefCode * 16 + d
          st := { st.adv ch with charRefCode := nextCode }
        | none =>
          if ch == ';' then
            st := { st.adv ';' with mode := .numericCharRefEnd }
          else
            st := { st with mode := .numericCharRefEnd }
      | none =>
        st := { st with mode := .numericCharRefEnd }

    | .decCharRef =>
      match st.peek? with
      | some ch =>
        if isAsciiDigit ch then
          let d := ch.toNat - 0x30
          let nextCode :=
            if st.charRefCode > 0x10FFFF then 0x110000
            else st.charRefCode * 10 + d
          st := { st.adv ch with charRefCode := nextCode }
        else if ch == ';' then
          st := { st.adv ';' with mode := .numericCharRefEnd }
        else
          st := { st with mode := .numericCharRefEnd }
      | none =>
        st := { st with mode := .numericCharRefEnd }

    | .numericCharRefEnd =>
      let decoded := Entities.decodeNumericCodePoint st.charRefCode
      st := { st with tempBuf := "" }
      st := st.flushCharRefChar decoded
      st := { st with mode := st.returnState }

  return (.eof, st)

/-! ### Frozen Public Entry Points (§5.2) -/

/-- Tokenize a UTF-8 HTML5 string starting in `initialState` (with optional `lastStartTag`
    for appropriate-end-tag matching in RCDATA/RAWTEXT/script states). -/
def tokenize (input : String)
    (initialState : TokenizerState := .data)
    (lastStartTag : Option String := none)
    (limits : ParseLimits := {}) :
    Except HtmlError (Array Token) := do
  let mut st ← State.init input initialState lastStartTag limits
  let mut tokens : Array Token := #[]
  while true do
    let (tok, st') ← nextToken st false
    st := st'
    tokens := tokens.push tok
    if tok == .eof then
      break
  return tokens

/-- Decode raw bytes (stripping UTF-8 BOM and replacing invalid UTF-8 with `U+FFFD`) and tokenize. -/
def tokenizeBytes (bytes : ByteArray)
    (initialState : TokenizerState := .data)
    (lastStartTag : Option String := none)
    (limits : ParseLimits := {}) :
    Except HtmlError (Array Token) := do
  let s ← decodeUtf8Lossy bytes limits
  tokenize s initialState lastStartTag limits

end Html.Tokenizer
