/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# String helpers returning `String`
-/

namespace LeanCFrontend.Str

def trim (s : String) : String := s.trimAscii.toString
def trimLeft (s : String) : String := s.trimAsciiStart.toString
def trimRight (s : String) : String := s.trimAsciiEnd.toString
def drop (s : String) (n : Nat) : String := (s.drop n).toString
def firstChar? (s : String) : Option Char := s.toList.head?

end LeanCFrontend.Str
