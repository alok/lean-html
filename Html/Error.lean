/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace Html

/-- 1-based line and column (Unicode scalar values), plus 0-based UTF-8 byte offset. -/
structure Pos where
  line : Nat := 1
  col : Nat := 1
  offset : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString Pos where
  toString p := s!"{p.line}:{p.col}"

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

namespace ErrorKind

def label : ErrorKind → String
  | .encoding => "encoding"
  | .limit => "limit"
  | .decode => "decode"
  | .invalidFragment => "invalid-fragment"

end ErrorKind

/-- Structured diagnostic for HTML5 parsing, selector queries, and limit enforcement. -/
structure HtmlError where
  kind : ErrorKind := .limit
  message : String
  pos : Pos := {}
  span : Option Span := none
  deriving Repr, BEq, Inhabited

/-- Resource and DoS protection limits enforced across tokenization and tree construction. -/
structure ParseLimits where
  maxInputBytes : Nat := 16 * 1024 * 1024
  maxDepth : Nat := 512
  maxNodes : Nat := 250_000
  maxAttributesPerElement : Nat := 1024
  maxOpenElements : Nat := 512
  maxActiveFormatting : Nat := 256
  maxAdoptionOuter : Nat := 8
  maxAdoptionInner : Nat := 3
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

namespace HtmlError

/-- Construct an `HtmlError` anchored at a single source position. -/
def mkAt (kind : ErrorKind) (pos : Pos) (message : String) : HtmlError :=
  { kind, message, pos, span := some { start := pos, stop := pos } }

/-- Construct an `HtmlError` covering a half-open source span. -/
def mkSpan (kind : ErrorKind) (span : Span) (message : String) : HtmlError :=
  { kind, message, pos := span.start, span := some span }

private def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

private def getSourceLine? (source : String) (lineNum : Nat) : Option String :=
  if lineNum == 0 then
    none
  else
    let lines := source.splitOn "\n"
    match lines[lineNum - 1]? with
    | none => none
    | some line =>
      if line.endsWith "\r" then
        some (line.dropEnd 1).copy
      else
        some line

/-- Render a human-friendly diagnostic, optionally including a source snippet and caret marker. -/
def pretty (e : HtmlError) (source : Option String := none)
    (fileName : Option String := none) : String :=
  let loc := match fileName with
    | some name => s!"{name}:{e.pos}"
    | none => s!"{e.pos}"
  let header := s!"error[{e.kind.label}] at {loc}: {e.message}"
  match source with
  | none => header
  | some src =>
    match getSourceLine? src e.pos.line with
    | none => header
    | some lineText =>
      let lineStr := toString e.pos.line
      let pad := repeatChar ' ' lineStr.length
      let colIdx := if e.pos.col > 0 then e.pos.col - 1 else 0
      let caretWidth := match e.span with
        | some sp =>
          if sp.start.line == sp.stop.line && sp.stop.col > sp.start.col then
            sp.stop.col - sp.start.col
          else 1
        | none => 1
      let caretPad := repeatChar ' ' colIdx
      let carets := repeatChar '^' caretWidth
      s!"{header}\n{pad} |\n{lineStr} | {lineText}\n{pad} | {caretPad}{carets}"

end HtmlError

instance : ToString HtmlError where
  toString e := s!"error[{e.kind.label}] at {e.pos}: {e.message}"

end Html
