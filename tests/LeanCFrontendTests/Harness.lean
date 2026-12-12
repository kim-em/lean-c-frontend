/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/

/-!
# A minimal unit-test harness
-/

namespace LeanCFrontendTests

structure TestCase where
  name : String
  run : IO (Option String)  -- `none` on success, or a failure message

def check (name : String) (cond : Bool) (msg : String := "condition is false") : TestCase :=
  { name, run := pure (if cond then none else some msg) }

def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : TestCase :=
  { name, run := pure <|
      if actual == expected then none
      else some s!"expected {repr expected}, got {repr actual}" }

def runAll (suites : List (String × List TestCase)) : IO UInt32 := do
  let mut failed := 0
  let mut total := 0
  for (suite, cases) in suites do
    for c in cases do
      total := total + 1
      match ← c.run with
      | none => pure ()
      | some m =>
        failed := failed + 1
        IO.eprintln s!"FAIL {suite}: {c.name}: {m}"
  IO.println s!"{total - failed}/{total} unit tests passed"
  return if failed == 0 then 0 else 1

end LeanCFrontendTests
