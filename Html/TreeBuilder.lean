/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.Tokenizer

namespace Html.TreeBuilder

-- Layer 0 frozen-signature stub: owned exclusively by the `html-parser` worker.

/-- Parse a full HTML5 document string into `Document`. -/
def parseDocument (_input : String) (_opts : ParseOptions := {}) :
    Except HtmlError Document :=
  .error (HtmlError.mkAt .limit {} "HTML5 tree builder not yet implemented")

/-- Parse raw bytes into `Document`. -/
def parseDocumentBytes (_bytes : ByteArray) (_opts : ParseOptions := {}) :
    Except HtmlError Document :=
  .error (HtmlError.mkAt .limit {} "HTML5 tree builder not yet implemented")

/-- Parse an HTML5 fragment in `ctx` (WHATWG §13.4) returning top-level child `Array Node`. -/
def parseFragment (_input : String) (_ctx : FragmentContext := {}) (_opts : ParseOptions := {}) :
    Except HtmlError (Array Node) :=
  .error (HtmlError.mkAt .limit {} "HTML5 tree builder not yet implemented")

/-- ByteArray variant of `parseFragment`. -/
def parseFragmentBytes (_bytes : ByteArray) (_ctx : FragmentContext := {}) (_opts : ParseOptions := {}) :
    Except HtmlError (Array Node) :=
  .error (HtmlError.mkAt .limit {} "HTML5 tree builder not yet implemented")

end Html.TreeBuilder
