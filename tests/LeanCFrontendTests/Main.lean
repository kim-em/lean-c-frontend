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
import LeanCFrontendTests.MinimalMath
import LeanCFrontendTests.Kernel
import LeanCFrontendTests.KernelExtends
import LeanCFrontendTests.KernelHeader
import LeanCFrontendTests.Compat
import LeanCFrontendTests.TypedSource
import LeanCFrontendTests.Embed
import LeanCFrontendTests.HostFenv
import LeanCFrontendTests.LowerTotal
import LeanCFrontendTests.LightPinned
import LeanCFrontendTests.SeparateChains
import LeanCFrontendTests.EraseEnums
import LeanCFrontendTests.UsedExternals
import LeanCFrontendTests.LinkCompat

/-- Every suite; `tests --suite NAME` runs only the suite `NAME` (as
`tests/interp/host-fenv.sh` does). -/
def main (args : List String) : IO UInt32 := do
  let all := LeanCFrontendTests.KernelTests.memorySuites ++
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
    LeanCFrontendTests.ElementwiseTests.suites ++ LeanCFrontendTests.MinimalMathTests.suites ++
    LeanCFrontendTests.CompatTests.suites ++
    LeanCFrontendTests.KernelTests.suites ++ LeanCFrontendTests.KernelExtendsTests.suites ++
    LeanCFrontendTests.KernelHeaderTests.suites ++
    LeanCFrontendTests.TypedSourceTests.suites ++ LeanCFrontendTests.LowerTotal.suites ++
    LeanCFrontendTests.EmbedTests.suites ++ LeanCFrontendTests.HostFenvTests.suites ++
    LeanCFrontendTests.SeparateChainTests.suites ++ LeanCFrontendTests.EraseEnumTests.suites ++
    LeanCFrontendTests.UsedExternalTests.suites ++ LeanCFrontendTests.LinkCompatTests.suites
  match args with
  | [] => LeanCFrontendTests.runAll all
  | ["--suite", name] =>
    match all.filter (·.1 == name) with
    | [] => IO.eprintln s!"tests: no suite named '{name}'"; return 2
    | sel => LeanCFrontendTests.runAll sel
  | _ => IO.eprintln "usage: tests [--suite NAME]"; return 2
