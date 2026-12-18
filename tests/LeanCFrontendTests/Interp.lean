/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-! Unit tests for the interpreter's helpers: the exploration order,
integer representations and `printf` formatting. The interpreter as a
whole is tested by `tests/interp/run.sh`. -/

namespace LeanCFrontendTests.InterpTests

open LeanCFrontend LeanCFrontend.Interp LeanCFrontend.Ast

def t := Target.x86_64_linux

def state : IState :=
  { ctx := mkCtx default t, cfg := {}, fuel := 1000 }

/-- `printf` of `fmt` with the given arguments, as a string (or the stop). -/
def printf (fmt : String) (args : Array (QualType × Value)) : String :=
  match (printfBytes fmt.toUTF8 args default).run state with
  | .ok (bs, _) _ => String.fromUTF8! bs
  | .error e _ => s!"stopped: {e.render}"

def intT := QualType.ofType (.int .int)
def longT := QualType.ofType (.int .long)
def uintT := QualType.ofType (.int .uint)
def dblT := QualType.ofType (.float .double)
def dbl (x : Int) : Value := .float (FloatBits.ofInt .binary64 x) false
/-- Bit patterns written as numbers are binary64 ones. -/
local instance : OfNat FloatBits n := ⟨.binary64 (BitVec.ofNat 64 n)⟩

def exploration : List TestCase :=
  [checkEq "no choices: done" (nextReplay #[]) none,
   checkEq "last choice exhausted" (nextReplay #[(1, 2)]) none,
   checkEq "increment the last open choice" (nextReplay #[(0, 2), (1, 2)]) (some #[1]),
   checkEq "deepest first" (nextReplay #[(0, 3), (0, 2)]) (some #[0, 1]),
   checkEq "after the deepest is exhausted" (nextReplay #[(0, 3), (1, 2)]) (some #[1])]

def representations : List TestCase :=
  [checkEq "toBits of -1" (toBits 32 (-1)) 0xffffffff,
   checkEq "ofBitsSigned" (ofBitsSigned 8 0xff) (-1),
   checkEq "wrap to signed char" (wrapKind t .schar 200) (-56),
   checkEq "wrap to unsigned short" (wrapKind t .ushort (-1)) 65535,
   checkEq "wrap to _Bool" (wrapKind t .bool 256) 1,
   checkEq "little-endian bytes" (leBytes 0x0102 2) #[.lit 2, .lit 1]]

def printfFormatting : List TestCase :=
  [checkEq "%d" (printf "%d|%5d|%-5d|%05d|%+d|% d" #[(intT, .int 42), (intT, .int (-42)), (intT, .int 7),
      (intT, .int (-7)), (intT, .int 3), (intT, .int 3)]) "42|  -42|7    |-0007|+3| 3",
   checkEq "precision on integers" (printf "%.3d|%.0d|%8.3x|%#o|%#X" #[(intT, .int 5), (intT, .int 0),
      (uintT, .int 255), (uintT, .int 8), (uintT, .int 255)]) "005||     0ff|010|0XFF",
   checkEq "%ld and %u of -1" (printf "%ld %u %hhu" #[(longT, .int (-1)), (uintT, .int 4294967295),
      (intT, .int 257)]) "-1 4294967295 1",
   checkEq "* width and precision" (printf "[%*d][%-*d][%.*f]" #[(intT, .int 4), (intT, .int 1),
      (intT, .int 3), (intT, .int 2), (intT, .int 2), (dblT, dbl 1)]) "[   1][2  ][1.00]",
   checkEq "%c and %%" (printf "%c%%%3c" #[(intT, .int 65), (intT, .int 66)]) "A%  B",
   checkEq "floats" (printf "%f %.2e %g %08.3f" #[(dblT, dbl 3), (dblT, dbl 12345),
      (dblT, dbl 100000000), (dblT, dbl (-2))]) "3.000000 1.23e+04 1e+08 -002.000",
   check "wrong argument type" ((printf "%d" #[(dblT, dbl 1)]).startsWith "stopped: ub printf-format"),
   check "missing argument" ((printf "%d %d" #[(intT, .int 1)]).startsWith "stopped: ub printf-format"),
   check "%n is unsupported" ((printf "%n" #[]).startsWith "stopped: unsupported printf-conversion"),
   checkEq "%a" (printf "%a|%.0a|%A|%#.0a|%010a|%+.2a" #[(dblT, .float 0x3FF8000000000000 false),
     (dblT, .float 0x3FF8000000000000 false), (dblT, .float 0x3FF8000000000000 false), (dblT, dbl 1),
     (dblT, dbl 0), (dblT, dbl (-2))]) "0x1.8p+0|0x2p+0|0X1.8P+0|0x1.p+0|0x00000p+0|-0x1.00p+1",
   checkEq "%a of subnormals, and ties to even" (printf "%a %.1a %.1a %.1a" #[(dblT, .float 1 false),
     (dblT, .float 0x3FF0800000000000 false), (dblT, .float 0x3FF1800000000000 false),
     (dblT, .float 0x7FEFFFFFFFFFFFFF false)]) "0x0.0000000000001p-1022 0x1.0p+0 0x1.2p+0 0x2.0p+1023"]

def suites : List (String × List TestCase) :=
  [("interpreter exploration", exploration), ("interpreter representations", representations),
   ("interpreter printf", printfFormatting)]

end LeanCFrontendTests.InterpTests
