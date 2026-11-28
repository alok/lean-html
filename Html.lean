/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html.Error
import Html.Types
import Html.Entities
import Html.Tokenizer
import Html.TreeBuilder
import Html.Query
import Html.Rewrite
import Html.Emit
import Html.Sanitize

namespace Html

/-- Parse a full WHATWG HTML5 document string into `Document`. -/
def parse (input : String) (opts : ParseOptions := {}) : Except HtmlError Document :=
  TreeBuilder.parseDocument input opts

/-- Parse raw bytes into a WHATWG HTML5 `Document`. -/
def parseBytes (bytes : ByteArray) (opts : ParseOptions := {}) : Except HtmlError Document :=
  TreeBuilder.parseDocumentBytes bytes opts

/-- Parse a WHATWG HTML5 fragment in `ctx` returning top-level child nodes. -/
def parseFragment (input : String) (ctx : FragmentContext := {}) (opts : ParseOptions := {}) :
    Except HtmlError (Array Node) :=
  TreeBuilder.parseFragment input ctx opts

/-- ByteArray variant of `parseFragment`. -/
def parseFragmentBytes (bytes : ByteArray) (ctx : FragmentContext := {})
    (opts : ParseOptions := {}) : Except HtmlError (Array Node) :=
  TreeBuilder.parseFragmentBytes bytes ctx opts

/-- Tokenize a UTF-8 HTML5 string starting in `state`. -/
def tokenize (input : String) (state : TokenizerState := .data)
    (lastStartTag : Option String := none) (limits : ParseLimits := {}) :
    Except HtmlError (Array Token) :=
  Tokenizer.tokenize input state lastStartTag limits

/-- Serialize a `Document` per WHATWG §13.3 HTML5 serialization rules. -/
def emit (doc : Document) : String :=
  Emit.emitDocument doc

/-- Serialize a fragment `Array Node` per WHATWG §13.3 HTML5 serialization rules. -/
def emitFragment (nodes : Array Node) : String :=
  Emit.emitNodes nodes

/-- Parse an HTML fragment, sanitize under `policy`, and serialize safely via WHATWG §13.3. -/
def sanitize (input : String) (policy : SanitizePolicy := Sanitize.defaultPolicy)
    (opts : ParseOptions := {}) : Except HtmlError String :=
  Sanitize.sanitizeFragment input policy opts

end Html
