/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontendTests.Skeleton
import CFrontendTests.CheckedEnv
import CFrontendTests.Syntax
import CFrontendTests.Elab
import CFrontendTests.Bodies
import CFrontendTests.Cpp
import CFrontendTests.Check
import CFrontendTests.Atomics
import CFrontendTests.Float
import CFrontendTests.Interp
import CFrontendTests.Json
import CFrontendTests.Complex
import CFrontendTests.Asm
import CFrontendTests.Integration
import CFrontendTests.Api
import CFrontendTests.Diagnostics

def main : IO UInt32 :=
  CFrontendTests.runAll (CFrontendTests.Skeleton.suites ++ CFrontendTests.SyntaxTests.suites ++
    CFrontendTests.ElabTests.suites ++ CFrontendTests.BodyTests.suites ++
    CFrontendTests.CppTests.suites ++ CFrontendTests.CheckTests.suites ++ CFrontendTests.AtomicTests.suites ++
    CFrontendTests.FloatTests.suites ++ CFrontendTests.InterpTests.suites ++
    CFrontendTests.JsonTests.suites ++ CFrontendTests.ComplexTests.suites ++
    CFrontendTests.AsmTests.suites ++ CFrontendTests.IntegrationTests.suites ++
    CFrontendTests.ApiTests.suites ++ CFrontendTests.DiagnosticTests.suites)
