/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Skeleton
import LeanCFrontendTests.CheckedEnv
import LeanCFrontendTests.Syntax
import LeanCFrontendTests.Elab
import LeanCFrontendTests.Check
import LeanCFrontendTests.Float
import LeanCFrontendTests.Interp
import LeanCFrontendTests.Json

def main : IO UInt32 :=
  LeanCFrontendTests.runAll (LeanCFrontendTests.Skeleton.suites ++ LeanCFrontendTests.SyntaxTests.suites ++
    LeanCFrontendTests.ElabTests.suites ++ LeanCFrontendTests.CheckTests.suites ++
    LeanCFrontendTests.FloatTests.suites ++ LeanCFrontendTests.InterpTests.suites ++
    LeanCFrontendTests.JsonTests.suites)
