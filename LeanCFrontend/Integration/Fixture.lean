/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program

/-!
# The integration fixture, as hand-built elaborated ASTs

`docs/INTERFACE.md` (*Integration fixture*) describes the programs in
`tests/integration/`: each has two translation units, `a.c` and `b.c`,
linked together, and the observations a correct build gives, in
`tests/integration/<fixture>/expected`. This module states, for each
translation unit, the elaborated AST (`LeanCFrontend.Ast.Program`) the frontend
must produce for it on `x86_64-linux`, written out by hand, so that a
compiler core can consume the fixture with no call to the elaborator: it
imports only the AST types.

The unit tests (`tests/LeanCFrontendTests/Integration.lean`) check that each
value passes `checkWellTyped`, that the elaborator produces exactly this
value from the file (lexed without preprocessing, so that source offsets are
offsets in the file), and the same declarations, tables and data (under the
normalisation of `--emit=decls`) through the whole pipeline, and they run the
linked units in the interpreter against `expected`.

Source positions are the positions of tokens in the files: line and column
from 1, and `offset` the byte offset in the file.

- `stage1`: the first fixture, for the core's skeleton: an external call
  and an initialised object defined in the other unit.
- `stage2`: the interface facts of the later milestones that cross a
  translation-unit boundary: a call into libc (`puts`), a string literal
  (an anonymous read-only global with a fresh name), static pointers (to
  the literal, and to an element of an object with internal linkage: a
  symbol plus an offset), a function with internal linkage, `double`
  arithmetic, constants and conversions, a thread-local object defined in
  one unit and used in the other, and an atomic object (a merged tentative
  definition, read-modify-written and loaded in the other unit).
- `stage3`: a variable length array in a function called from the other
  unit: its hidden bound, its allocation and frees, subscripts and a
  runtime `sizeof`.
- `stage4`: an extended `asm` statement (x86-64 only), with a register
  output and input.
-/

namespace LeanCFrontend.Integration.Fixture

open LeanCFrontend LeanCFrontend.Ast

/-! ## Vocabulary -/

def q (t : CType) : QualType := .ofType t
def intT : QualType := q (.int .int)
def longT : QualType := q (.int .long)
def doubleT : QualType := q (.float .double)
def charT : QualType := q (.int .char)
def constCharT : QualType := .mk (.int .char) { const := true } none
def ptrT (p : QualType) : QualType := q (.pointer p)
def atomicLongT : QualType := q (.atomic (.int .long) 8 8)

def pos (file : String) (line col offset : Nat) : SrcPos := { file, line, col, offset }

def rv (n : ExprNode) (t : QualType) (l : SrcPos) : Expr := .mk n t .rvalue l
def lv (n : ExprNode) (t : QualType) (l : SrcPos) : Expr := .mk n t .lvalue l
/-- A named object or function with external or internal linkage. -/
def glob (sym : String) (t : QualType) (l : SrcPos) : Expr := lv (.var (.global sym)) t l
/-- A local object (here, only parameters). -/
def loc (name : String) (t : QualType) (l : SrcPos) : Expr := lv (.var (.local name)) t l
/-- Lvalue conversion: the value of an object, of the unqualified type. -/
def load (e : Expr) : Expr := rv (.conv .lvalue e false false []) e.ty.unqual e.loc
/-- A conversion of kind `k` to `t`, at the operand's position. -/
def conv (k : ConvKind) (t : QualType) (e : Expr) : Expr := rv (.conv k e false false []) t e.loc
/-- The conversion of a cast expression, of kind `k` to `t` (`fromCast`). -/
def castE (k : ConvKind) (t : QualType) (e : Expr) : Expr := rv (.conv k e true false []) t e.loc
def int (v : Int) (l : SrcPos) : Expr := rv (.intConst v) intT l
def dbl (bits : BitVec 64) (l : SrcPos) : Expr := rv (.floatConst (.binary64 bits)) doubleT l

/-- A call of the function `sym` of type `ft`; `at` is the position of the
`(`, where the call is, and `fnAt` that of the function's name. -/
def call (sym : String) (ft : FunType) (args : Array Expr) (fnAt at_ : SrcPos) : Expr :=
  let callee := conv .functionDecay (ptrT (q (.function ft))) (glob sym (q (.function ft)) fnAt)
  rv (.call callee args ft false) ft.ret at_

/-- The parameter `name` of type `t`, declared at `l`. -/
def param (name : String) (t : QualType) (align : Nat) (l : SrcPos) : Param :=
  { var := { name, source := name, type := t, align, loc := l }, incoming := t }

/-- One file-scope declaration (`DeclLoc`). -/
def fileDecl (l : SrcPos) (status : DefStatus) (storage : DeclStorage := .none) : DeclLoc :=
  { loc := l, scope := .file, status, storage }

/-- The object as defined by its one declaration, with `storage`. -/
def asDefined (g : GlobalVar) (status : DefStatus := .definition) (storage : DeclStorage := .none) :
    GlobalVar :=
  { g with status, declLocs := #[fileDecl g.loc status storage] }

/-- A declaration of an object defined in another translation unit. -/
def externObj (name : String) (t : QualType) (align : Nat) (l : SrcPos)
    (threadLocal : Bool := false) : GlobalVar :=
  { name, symbol := name, type := t, linkage := .external, status := .declaration,
    threadLocal, align, loc := l, declLocs := #[fileDecl l .declaration .extern] }

/-- A declaration of a function defined elsewhere. -/
def externFn (name : String) (ft : FunType) (l : SrcPos) : FunctionDecl :=
  { name, symbol := name, type := ft, linkage := .external, definition := .none,
    isInline := false, noreturn := false, loc := l, declLocs := #[fileDecl l .declaration] }

/-- A function definition: external, or internal for `static`. -/
def defFn (name : String) (ft : FunType) (params : Array Param) (body : Array Stmt)
    (l : SrcPos) (internal : Bool := false) : FunctionDecl :=
  { name, symbol := name, type := ft,
    linkage := if internal then .internal else .external,
    definition := if internal then .internal else .external,
    isInline := false, noreturn := false,
    body := some { params, locals := #[], body := .block #[] body }, loc := l,
    declLocs := #[fileDecl l .definition (if internal then .static else .none)] }

/-- The composite table's entry 0 on x86-64: the System V `va_list`
structure, which every program carries (`docs/AST.md`, *Builtins*). -/
def vaListTag : Composite :=
  { tag := some "__va_list_tag", isUnion := false,
    members := #[
      { name := some "gp_offset", type := q (.int .uint), offset := 0, align := 4 },
      { name := some "fp_offset", type := q (.int .uint), offset := 4, align := 4 },
      { name := some "overflow_arg_area", type := ptrT (q .void), offset := 8, align := 8 },
      { name := some "reg_save_area", type := ptrT (q .void), offset := 16, align := 8 }],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def program (globals : Array GlobalVar) (functions : Array FunctionDecl)
    (strings : Array StringData := #[]) (usedExternals : Array String := #[]) : Program :=
  { target := "x86_64-linux", composites := #[vaListTag], enums := #[], globals, functions,
    strings, usedExternals }

/-- The program `p` of the unit `file`: one section, the whole file
(`Program.sections`, #402). -/
def inFile (file : String) (p : Program) : Program := { p with sections := #[(file, 0)] }

/-- `int (int, int)` -/
def addType : FunType := .mk intT [intT, intT] false true
/-- `int (void)` -/
def mainType : FunType := .mk intT [] false true

/-! ## Stage 1

```c
/* a.c */
extern int counter;
int add(int, int);
int main(void) { return add(counter, 2) == 42 ? 0 : 1; }

/* b.c */
int counter = 40;
int add(int a, int b) { return a + b; }
```
-/

namespace Stage1

def a := pos "a.c"
def b := pos "b.c"

/-- `add(counter, 2) == 42 ? 0 : 1` -/
def mainResult : Expr :=
  let sum := call "add" addType #[load (glob "counter" intT (a 3 29 67)), int 2 (a 3 38 76)]
    (a 3 25 63) (a 3 28 66)
  rv (.cond (rv (.cmp .eq (.signed 32) sum (int 42 (a 3 44 82)) false) intT (a 3 41 79))
    (int 0 (a 3 49 87)) (int 1 (a 3 53 91))) intT (a 3 47 85)

def unitA : Program := inFile "a.c" <|
  program
    #[externObj "counter" intT 4 (a 1 12 11)]
    #[externFn "add" addType (a 2 5 24),
      -- Reaching the end of `main` returns 0 (C11 5.1.2.2.3): the
      -- elaborator adds that `return 0`, at the definition's start.
      defFn "main" mainType #[] #[.ret (some mainResult), .ret (some (int 0 (a 3 1 39)))]
        (a 3 5 43)]
    (usedExternals := #["add", "counter"])

def unitB : Program := inFile "b.c" <|
  program
    #[{ asDefined (externObj "counter" intT 4 (b 1 5 4)) with
        init := some { typed := .scalar (int 40 (b 1 15 14)), flat := #[.int 4 40] } }]
    #[defFn "add" addType #[param "a" intT 4 (b 2 13 30), param "b" intT 4 (b 2 20 37)]
        #[.ret (some (rv (.arith .add (.signed 32) (load (loc "a" intT (b 2 32 49)))
          (load (loc "b" intT (b 2 36 53))) false) intT (b 2 34 51)))]
        (b 2 5 22)]

end Stage1

/-- The first fixture: `tests/integration/fixture/a.c` and `b.c`. -/
def stage1 : Array (String × Program) := #[("a.c", Stage1.unitA), ("b.c", Stage1.unitB)]

/-! ## Stage 2

```c
/* a.c */
int puts(const char *);
extern int counter;
extern _Thread_local int ticks;
extern _Atomic long hits;
extern const char *greeting;
extern int *third;
int add(int, int);
double half(double);
int main(void) {
  hits += 2;
  ticks = add(ticks, 1);
  puts(greeting);
  return add(counter, *third) == 43 && half(5.0) == 2.5 && hits == 2 && ticks == 8 ? 0 : 1;
}

/* b.c */
int counter = 40;
_Thread_local int ticks = 7;
_Atomic long hits;
const char *greeting = "hello from b.c";
static int table[3] = {1, 2, 3};
int *third = &table[2];
static int twice(int x) { return 2 * x; }
int add(int a, int b) { return a + b; }
double half(double x) { return x / twice(1); }
```
-/

namespace Stage2

def a := pos "a.c"
def b := pos "b.c"

/-- `int (const char *)` -/
def putsType : FunType := .mk intT [ptrT constCharT] false true
/-- `double (double)` -/
def halfType : FunType := .mk doubleT [doubleT] false true
/-- `int (int)` -/
def twiceType : FunType := .mk intT [intT] false true

/-- The binary64 bit patterns of 5.0, 2.5 and 2.0. -/
def bits5 : Nat := 0x4014000000000000
def bits2_5 : Nat := 0x4004000000000000

def eq (k : CmpKind) (l r : Expr) (at_ : SrcPos) : Expr := rv (.cmp .eq k l r false) intT at_
def and_ (l r : Expr) (at_ : SrcPos) : Expr := rv (.logAnd l r) intT at_

/-- `hits += 2`: an atomic read-modify-write, sequentially consistent
(C11 6.5.16.2p3), computed in `long`. -/
def hitsPlus2 : Expr :=
  rv (.atomicRMW (.arith .add (.signed 64) longT .usualArith .assign)
      (glob "hits" atomicLongT (a 10 3 209)) (conv .usualArith longT (int 2 (a 10 11 217)))
      false .seqCst) longT (a 10 8 214)

/-- `ticks = add(ticks, 1)` -/
def ticksUpdate : Expr :=
  rv (.assign (glob "ticks" intT (a 11 3 222))
      (call "add" addType #[load (glob "ticks" intT (a 11 15 234)), int 1 (a 11 22 241)]
        (a 11 11 230) (a 11 14 233))) intT (a 11 9 228)

/-- `puts(greeting)` -/
def putsGreeting : Expr :=
  call "puts" putsType #[load (glob "greeting" (ptrT constCharT) (a 12 8 252))]
    (a 12 3 247) (a 12 7 251)

/-- `add(counter, *third) == 43 && half(5.0) == 2.5 && hits == 2 && ticks == 8 ? 0 : 1` -/
def mainResult : Expr :=
  let third := load (lv (.deref (load (glob "third" (ptrT intT) (a 13 24 286))) false) intT (a 13 23 285))
  let c1 := eq (.signed 32)
    (call "add" addType #[load (glob "counter" intT (a 13 14 276)), third] (a 13 10 272) (a 13 13 275))
    (int 43 (a 13 34 296)) (a 13 31 293)
  let c2 := eq .double (call "half" halfType #[dbl bits5 (a 13 45 307)] (a 13 40 302) (a 13 44 306))
    (dbl bits2_5 (a 13 53 315)) (a 13 50 312)
  let c3 := eq (.signed 64) (rv (.atomicLoad (glob "hits" atomicLongT (a 13 60 322)) .seqCst false) longT (a 13 60 322))
    (conv .usualArith longT (int 2 (a 13 68 330))) (a 13 65 327)
  let c4 := eq (.signed 32) (load (glob "ticks" intT (a 13 73 335))) (int 8 (a 13 82 344)) (a 13 79 341)
  rv (.cond (and_ (and_ (and_ c1 c2 (a 13 37 299)) c3 (a 13 57 319)) c4 (a 13 70 332))
    (int 0 (a 13 86 348)) (int 1 (a 13 90 352))) intT (a 13 84 346)

def unitA : Program := inFile "a.c" <|
  program
    #[externObj "counter" intT 4 (a 2 12 35),
      externObj "ticks" intT 4 (a 3 26 69) (threadLocal := true),
      externObj "hits" atomicLongT 8 (a 4 21 96),
      externObj "greeting" (ptrT constCharT) 8 (a 5 20 121),
      externObj "third" (ptrT intT) 8 (a 6 13 143)]
    #[externFn "puts" putsType (a 1 5 4),
      externFn "add" addType (a 7 5 154),
      externFn "half" halfType (a 8 8 176),
      defFn "main" mainType #[]
        #[.expr hitsPlus2, .expr ticksUpdate, .expr putsGreeting, .ret (some mainResult),
          .ret (some (int 0 (a 9 1 190)))]
        (a 9 5 194)]
    (usedExternals := #["add", "counter", "greeting", "half", "hits", "puts", "third", "ticks"])

/-- The string literal `"hello from b.c"`, as the anonymous read-only array
`.str.greeting.0`, owned by `greeting` (a name no C identifier can have). -/
def greetingText : StringData :=
  { symbol := ".str.greeting.0", elem := .char, units := "hello from b.c".toList.toArray.map (·.toNat) |>.push 0 }

def strArrayT : QualType := q (.array charT (.fixed 15))

def unitB : Program := inFile "b.c" <|
  let defn (g : GlobalVar) (typed : StaticInit) (flat : Array DataItem) : GlobalVar :=
    { asDefined g with init := some { typed, flat } }
  program
    #[defn (externObj "counter" intT 4 (b 1 5 4)) (.scalar (int 40 (b 1 15 14))) #[.int 4 40],
      defn (externObj "ticks" intT 4 (b 2 19 36) (threadLocal := true)) (.scalar (int 7 (b 2 27 44)))
        #[.int 4 7],
      -- A tentative definition, zero-initialised, with no initialiser.
      asDefined (externObj "hits" atomicLongT 8 (b 3 14 60)) .tentative,
      defn (externObj "greeting" (ptrT constCharT) 8 (b 4 13 78))
        (.scalar (conv .pointerToPointer (ptrT constCharT)
          (conv .arrayDecay (ptrT charT) (lv (.stringLit ".str.greeting.0") strArrayT (b 4 24 89)))))
        #[.addr ".str.greeting.0" 0],
      { defn (externObj "table" (q (.array intT (.fixed 3))) 4 (b 5 12 118))
          (.array #[.scalar (int 1 (b 5 24 130)), .scalar (int 2 (b 5 27 133)), .scalar (int 3 (b 5 30 136))])
          #[.int 4 1, .int 4 2, .int 4 3] with
          linkage := .internal, declLocs := #[fileDecl (b 5 12 118) .definition .static] },
      defn (externObj "third" (ptrT intT) 8 (b 6 6 145))
        (.scalar (rv (.addrOf (lv (.deref (rv (.ptrAdd
            (conv .arrayDecay (ptrT intT) (glob "table" (q (.array intT (.fixed 3))) (b 6 15 154)))
            (int 2 (b 6 21 160)) 4 false) (ptrT intT) (b 6 20 159)) true) intT (b 6 20 159)))
          (ptrT intT) (b 6 14 153)))
        #[.addr "table" 8]]
    #[defFn "twice" twiceType #[param "x" intT 4 (b 7 22 185)]
        #[.ret (some (rv (.arith .mul (.signed 32) (int 2 (b 7 34 197)) (load (loc "x" intT (b 7 38 201))) false)
          intT (b 7 36 199)))]
        (b 7 12 175) (internal := true),
      defFn "add" addType #[param "a" intT 4 (b 8 13 218), param "b" intT 4 (b 8 20 225)]
        #[.ret (some (rv (.arith .add (.signed 32) (load (loc "a" intT (b 8 32 237)))
          (load (loc "b" intT (b 8 36 241))) false) intT (b 8 34 239)))]
        (b 8 5 210),
      defFn "half" halfType #[param "x" doubleT 8 (b 9 20 265)]
        #[.ret (some (rv (.arith .div .double (load (loc "x" doubleT (b 9 32 277)))
          (conv .usualArith doubleT (call "twice" twiceType #[int 1 (b 9 42 287)] (b 9 36 281) (b 9 41 286))) false)
          doubleT (b 9 34 279)))]
        (b 9 8 253)]
    #[greetingText]

end Stage2

/-- The second fixture: `tests/integration/fixture-m9/a.c` and `b.c`. -/
def stage2 : Array (String × Program) := #[("a.c", Stage2.unitA), ("b.c", Stage2.unitB)]

/-! ## Stage 3

```c
/* a.c */
int total(int n);
int main(void) { return total(4) == 26 ? 0 : 1; }

/* b.c */
int total(int n) {
  int v[n];
  v[0] = n;
  v[n - 1] = 6;
  return v[0] + v[n - 1] + (int)sizeof v;
}
```
-/

namespace Stage3

def a := pos "a.c"
def b := pos "b.c"

/-- `int (int)` -/
def totalType : FunType := .mk intT [intT] false true
def sizeT : QualType := q (.int .ulong)
/-- The hidden `size_t` object holding `v`'s length (`docs/AST.md`,
*Variably modified types*). -/
def bound : String := "__vla_bound.0"
def vlaT : QualType := q (.array intT (.variable bound))

def unitA : Program := inFile "a.c" <|
  program #[]
    #[externFn "total" totalType (a 1 5 4),
      defFn "main" mainType #[]
        #[.ret (some (rv (.cond
            (rv (.cmp .eq (.signed 32) (call "total" totalType #[int 4 (a 2 31 48)] (a 2 25 42) (a 2 30 47))
              (int 26 (a 2 37 54)) false) intT (a 2 34 51))
            (int 0 (a 2 42 59)) (int 1 (a 2 46 63))) intT (a 2 40 57))),
          .ret (some (int 0 (a 2 1 18)))]
        (a 2 5 22)]
    (usedExternals := #["total"])

/-- The canonical size of `v`: its length times the element size, in
`size_t`. -/
def vSize (l : SrcPos) : Expr :=
  rv (.arith .mul (.unsigned 64) (load (loc bound sizeT l)) (rv (.intConst 4) sizeT l) false) sizeT l

/-- `v[i]`, the subscript at `at_`. -/
def elem (i : Expr) (vAt at_ : SrcPos) : Expr :=
  lv (.deref (rv (.ptrAdd (conv .arrayDecay (ptrT intT) (loc "v" vlaT vAt)) i 4 false) (ptrT intT) at_) true)
    intT at_

def nAt (l : SrcPos) : Expr := load (loc "n" intT l)

def unitB : Program := inFile "b.c" <|
  let total := defFn "total" totalType #[param "n" intT 4 (b 1 15 14)]
    #[.vlaBound bound (nAt (b 2 9 27)),
      .vlaAlloc "v" (vSize (b 2 7 25)) 4,
      .expr (rv (.assign (elem (int 0 (b 3 5 35)) (b 3 3 33) (b 3 4 34)) (nAt (b 3 10 40))) intT (b 3 8 38)),
      .expr (rv (.assign (elem (rv (.arith .sub (.signed 32) (nAt (b 4 5 47)) (int 1 (b 4 9 51)) false) intT (b 4 7 49))
          (b 4 3 45) (b 4 4 46)) (int 6 (b 4 14 56))) intT (b 4 12 54)),
      .vlaExit #["v"] (.ret (some (rv (.arith .add (.signed 32)
        (rv (.arith .add (.signed 32) (load (elem (int 0 (b 5 12 70)) (b 5 10 68) (b 5 11 69)))
          (load (elem (rv (.arith .sub (.signed 32) (nAt (b 5 19 77)) (int 1 (b 5 23 81)) false) intT (b 5 21 79))
            (b 5 17 75) (b 5 18 76))) false) intT (b 5 15 73))
        (castE .cast intT (rv (.vlaSizeof vlaT (vSize (b 5 33 91))) sizeT (b 5 33 91))) false) intT (b 5 26 84)))),
      .vlaFree #["v"]]
    (b 1 5 4)
  -- The bound is a local of the body's block; the array is a local that
  -- no block lists (its lifetime runs from `vlaAlloc` to its free).
  let body := total.body.get!
  program #[]
    #[{ total with body := some { body with
        -- The bound is at the array declarator's `[`.
        locals := #[{ name := bound, type := sizeT, align := 8, loc := b 2 8 26 },
                    -- (Subscripted: the array decays, #285.)
                    { name := "v", source := "v", type := vlaT, align := 4, loc := b 2 7 25,
                      notRegisterable := true }],
        body := match body.body with
          | .block _ ss => .block #[bound] ss
          | s => s } }]

end Stage3

/-- The third fixture: `tests/integration/fixture-m10/a.c` and `b.c`. -/
def stage3 : Array (String × Program) := #[("a.c", Stage3.unitA), ("b.c", Stage3.unitB)]

/-! ## Stage 4

For x86-64 only (the template is x86-64 assembly).

```c
/* a.c */
int twice(int);
int main(void) { return twice(21) == 42 ? 0 : 1; }

/* b.c */
int twice(int x) {
  int r;
  __asm__("leal (%1,%1), %0" : "=r"(r) : "r"(x));
  return r;
}
```
-/

namespace Stage4

def a := pos "a.c"
def b := pos "b.c"

/-- `int (int)` -/
def twiceType : FunType := .mk intT [intT] false true

def unitA : Program := inFile "a.c" <|
  program #[]
    #[externFn "twice" twiceType (a 1 5 4),
      defFn "main" mainType #[]
        #[.ret (some (rv (.cond
            (rv (.cmp .eq (.signed 32) (call "twice" twiceType #[int 21 (a 2 31 46)] (a 2 25 40) (a 2 30 45))
              (int 42 (a 2 38 53)) false) intT (a 2 35 50))
            (int 0 (a 2 43 58)) (int 1 (a 2 47 62))) intT (a 2 41 56))),
          .ret (some (int 0 (a 2 1 16)))]
        (a 2 5 20)]
    (usedExternals := #["twice"])

/-- The `asm` statement: one output in a general register, written, and
one input in a general register; not volatile (it has an output and is
not written `volatile`). -/
def asmInfo : AsmInfo :=
  { template := "leal (%1,%1), %0", volatile := false,
    outputs := #[{ mode := .write, constraint := { places := [.reg .r] } }],
    inputs := #[{ constraint := { places := [.reg .r] } }],
    loc := b 3 3 30 }

def unitB : Program := inFile "b.c" <|
  let twice := defFn "twice" twiceType #[param "x" intT 4 (b 1 15 14)]
    #[.init "r" #[],
      .asm asmInfo #[loc "r" intT (b 3 37 64)] #[load (loc "x" intT (b 3 46 73))],
      .ret (some (load (loc "r" intT (b 4 10 87))))]
    (b 1 5 4)
  let body := twice.body.get!
  program #[]
    #[{ twice with body := some { body with
        locals := #[{ name := "r", source := "r", type := intT, align := 4, loc := b 2 7 25 }],
        body := match body.body with
          | .block _ ss => .block #["r"] ss
          | s => s } }]

end Stage4

/-- The fourth fixture, for x86-64: `tests/integration/fixture-m13/a.c` and
`b.c`. -/
def stage4 : Array (String × Program) := #[("a.c", Stage4.unitA), ("b.c", Stage4.unitB)]

end LeanCFrontend.Integration.Fixture
