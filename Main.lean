/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import CFrontend

def main (args : List String) : IO UInt32 := CFrontend.Cli.main args
