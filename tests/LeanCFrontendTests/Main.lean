/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Skeleton
import LeanCFrontendTests.CheckedEnv
import LeanCFrontendTests.Syntax
import LeanCFrontendTests.Elab
import LeanCFrontendTests.Bodies
import LeanCFrontendTests.Cpp
import LeanCFrontendTests.Check
import LeanCFrontendTests.Atomics
import LeanCFrontendTests.Float
import LeanCFrontendTests.Interp
import LeanCFrontendTests.Json
import LeanCFrontendTests.Complex
import LeanCFrontendTests.Asm
import LeanCFrontendTests.Integration
import LeanCFrontendTests.Api
import LeanCFrontendTests.Diagnostics
import LeanCFrontendTests.Fidelity
import LeanCFrontendTests.Typedefs
import LeanCFrontendTests.Pinned
import LeanCFrontendTests.InlineC
import LeanCFrontendTests.Provenance
import LeanCFrontendTests.Elementwise
import LeanCFrontendTests.Kernel
import LeanCFrontendTests.Compat
import LeanCFrontendTests.TypedSource
import LeanCFrontendTests.Embed

def main : IO UInt32 :=
  LeanCFrontendTests.runAll (LeanCFrontendTests.KernelTests.memorySuites ++
    LeanCFrontendTests.Skeleton.suites ++ LeanCFrontendTests.SyntaxTests.suites ++
    LeanCFrontendTests.ElabTests.suites ++ LeanCFrontendTests.BodyTests.suites ++
    LeanCFrontendTests.CppTests.suites ++ LeanCFrontendTests.CheckTests.suites ++ LeanCFrontendTests.AtomicTests.suites ++
    LeanCFrontendTests.FloatTests.suites ++ LeanCFrontendTests.InterpTests.suites ++
    LeanCFrontendTests.JsonTests.suites ++ LeanCFrontendTests.ComplexTests.suites ++
    LeanCFrontendTests.AsmTests.suites ++ LeanCFrontendTests.IntegrationTests.suites ++
    LeanCFrontendTests.ApiTests.suites ++ LeanCFrontendTests.DiagnosticTests.suites ++
    LeanCFrontendTests.FidelityTests.suites ++ LeanCFrontendTests.TypedefTests.suites ++
    LeanCFrontendTests.PinnedTests.suites ++ LeanCFrontendTests.InlineCTests.suites ++
    LeanCFrontendTests.ProvenanceTests.suites ++
    LeanCFrontendTests.ElementwiseTests.suites ++ LeanCFrontendTests.CompatTests.suites ++
    LeanCFrontendTests.KernelTests.suites ++
    LeanCFrontendTests.TypedSourceTests.suites ++
    LeanCFrontendTests.EmbedTests.suites)
