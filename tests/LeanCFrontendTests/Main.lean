/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the MIT licence, see the file LICENSE.
-/
import LeanCFrontendTests.Skeleton

def main : IO UInt32 :=
  LeanCFrontendTests.runAll LeanCFrontendTests.Skeleton.suites
