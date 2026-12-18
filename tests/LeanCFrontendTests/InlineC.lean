/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontendEmbed

/-!
Unit tests of `inline_c`'s pieces (#220, `LeanCFrontendEmbed/InlineC.lean`):
the source of each form of literal, with the offset of its first byte when
the literal's text is the source as written; the delimiter `⸨c| … ⸩` as
parsed; the mapping of a C range in the unit to a range of the Lean file;
and the reading of `lean --json` messages by `update-inline`.
`tests/embed/run.sh` tests the elaborator itself in a consumer package.
-/

namespace LeanCFrontendTests.InlineCTests

open Lean Lean.Parser LeanCFrontend LeanCFrontend.Embed

def ioCheck (name : String) (t : IO (Option String)) : TestCase := { name, run := t }

/-- A string literal node with the atom `text`. -/
def strLit (text : String) : Syntax := Syntax.mkLit strLitKind text

/-- The parse of `inline_c`'s literal in `input` by `cBlock`: the atom, or
the error. -/
def parseBlock (input : String) : IO (Except String String) := do
  let env ← mkEmptyEnvironment
  let c := mkInputContext input "<test>"
  let s := cBlock.fn.run c { env, options := {} } (getTokenTable env) (mkParserState input)
  if !s.allErrors.isEmpty then return .error (s.toErrorMsg c)
  return .ok (s.stxStack.back[0].getAtomVal)

def range (l1 c1 l2 c2 : Nat) (file := "u.c") : SrcRange :=
  { start := { file, line := l1, col := c1 }, stop := { file, line := l2, col := c2 } }

/-- The byte range of `mapRange`'s result. -/
def mapped (src : String) (r : SrcRange) (base := 100) : Option (Nat × Nat) :=
  (mapRange "u.c" src.toUTF8 base r).bind fun s => s.getRange?.map fun r => (r.start.byteIdx, r.stop.byteIdx)

def tests : List TestCase :=
  [checkEq "a raw string literal: its source, from after r#\""
     (inlineSource? (strLit "r#\"int x;\n\"#")) (some ("int x;\n", some 3)),
   checkEq "a raw string literal with two hashes"
     (inlineSource? (strLit "r##\"a\"#b\"##")) (some ("a\"#b", some 4)),
   checkEq "a string literal without escapes: from after the quote"
     (inlineSource? (strLit "\"int x;\"")) (some ("int x;", some 1)),
   checkEq "a string literal with an escape: its value, at no offset"
     (inlineSource? (strLit "\"int\\tx;\"")) (some ("int\tx;", none)),
   checkEq "a C block: its source, from after ⸨c|"
     (inlineSource? (Syntax.mkLit `cBlock "⸨c|\nint é;\n⸩")) (some ("\nint é;\n", some 5)),
   ioCheck "⸨c| … ⸩ is parsed to the first ⸩, with no escapes" do
     match ← parseBlock "⸨c|int x = \"⸨\\\"\"; ⸩ rest ⸩" with
     | .ok a => return if a == "⸨c|int x = \"⸨\\\"\"; ⸩" then none else some s!"atom {a}"
     | .error e => return some e,
   ioCheck "an unclosed ⸨c| block is an error" do
     match ← parseBlock "⸨c|int x;" with
     | .ok a => return some s!"parsed {a}"
     | .error e => return if (e.splitOn "not closed").length > 1 then none else some e,
   ioCheck "a block that does not start with ⸨c| is an error" do
     match ← parseBlock "⸨d|int x;⸩" with
     | .ok a => return some s!"parsed {a}"
     | .error _ => return none,
   -- Columns are bytes: `é` is two.
   checkEq "a C range on the second line, mapped into the Lean file"
     (mapped "\nint é = zz;\n" (range 2 10 2 11)) (some (110, 112)),
   checkEq "a range ending in a two-byte character ends after it"
     (mapped "int é;" (range 1 5 1 5)) (some (104, 106)),
   checkEq "a column past the end of its line stays on the line"
     (mapped "ab\ncd" (range 1 9 1 9)) (some (102, 103)),
   checkEq "a range in another file is not mapped"
     (mapped "int x;" (range 1 1 1 3 (file := "inc/a.h"))) none,
   checkEq "a line past the end is not mapped"
     (mapped "int x;" (range 3 1 3 1)) none,
   checkEq "lean --json messages: severity, position and text"
     (jsonMessages "✔ [1/2] Built X\n{\"severity\":\"error\",\"pos\":{\"line\":3,\"column\":21},\"fileName\":\"F.lean\",\"data\":\"inline_c: e\"}\n")
     #[("error", "F.lean:3:21", "inline_c: e")]]

def suites : List (String × List TestCase) := [("inline_c", tests)]

end LeanCFrontendTests.InlineCTests
