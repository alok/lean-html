/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace Html.Entities

-- Layer 0 frozen-signature stub: owned exclusively by the `html-parser` worker.

/-- Lookup a WHATWG §13.5 named character reference starting at `pos` (immediately after `&`).
    Returns `(decodedString, bytesConsumed, endedWithSemicolon)` when matched. -/
def matchNamed? (_input : String) (_pos : String.Pos.Raw) (_inAttribute : Bool) :
    Option (String × Nat × Bool) :=
  none

/-- Decode a numeric character reference with WHATWG §13.2.5.80 Windows-1252 remapping
    and replacement of NUL, surrogates, and out-of-range values by `U+FFFD`. -/
def decodeNumericCodePoint (n : Nat) : Char :=
  if n == 0 || n > 0x10FFFF || (0xD800 ≤ n && n ≤ 0xDFFF) then
    '\uFFFD'
  else if h : n.toUInt32.isValidChar then
    ⟨n.toUInt32, h⟩
  else
    '\uFFFD'

end Html.Entities
