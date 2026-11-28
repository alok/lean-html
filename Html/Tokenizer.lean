/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.Entities

namespace Html.Tokenizer

-- Layer 0 frozen-signature stub: owned exclusively by the `html-parser` worker.

/-- Tokenize a UTF-8 HTML5 string starting in `initialState`. -/
def tokenize (_input : String)
    (_initialState : TokenizerState := .data)
    (_lastStartTag : Option String := none)
    (_limits : ParseLimits := {}) :
    Except HtmlError (Array Token) :=
  .error (HtmlError.mkAt .limit {} "HTML5 tokenizer not yet implemented")

/-- Decode UTF-8 bytes and tokenize. -/
def tokenizeBytes (_bytes : ByteArray)
    (_initialState : TokenizerState := .data)
    (_lastStartTag : Option String := none)
    (_limits : ParseLimits := {}) :
    Except HtmlError (Array Token) :=
  .error (HtmlError.mkAt .limit {} "HTML5 tokenizer not yet implemented")

end Html.Tokenizer
