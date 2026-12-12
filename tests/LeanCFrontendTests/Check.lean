/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for the checker (`LeanCFrontend.Check`): small hand-built
elaborated programs that must pass, and mutations of them that must fail.
-/

namespace LeanCFrontendTests.CheckTests

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check

def t := Target.x86_64_linux
def pos : SrcPos := ⟨"t.c", 1, 1⟩

def ty (c : CType) : QualType := .ofType c
def intT := ty (.int .int)
def uintT := ty (.int .uint)
def charT := ty (.int .char)
def longT := ty (.int .long)
def voidT := ty .void
def ptr (q : QualType) : QualType := ty (.pointer q)
def constCharT : QualType := .mk (.int .char) { const := true } none

def e (n : ExprNode) (q : QualType) (c : ValueCat := .rvalue) : Expr := .mk n q c pos
def lv (n : ExprNode) (q : QualType) : Expr := e n q .lvalue
def local_ (n : String) (q : QualType) : Expr := lv (.var (.local n)) q
def rd (x : Expr) : Expr := e (.conv .lvalue x) x.ty.unqual
def ic (v : Int) (q : QualType := intT) : Expr := e (.intConst v) q

def var (n : String) (q : QualType) : LocalVar := { name := n, type := q, align := 4, loc := pos }
def param (n : String) (q : QualType) : Param := { var := var n q, incoming := q }

def fn (name : String) (ft : FunType) (params : Array Param := #[]) (locals : Array LocalVar := #[])
    (body : Option Stmt := none) : FunctionDecl :=
  { name, symbol := name, type := ft, linkage := .external,
    definition := if body.isSome then .external else .none, isInline := false, noreturn := false,
    body := body.map fun b => { params, locals, body := b }, loc := pos }

def prog (functions : Array FunctionDecl) (globals : Array GlobalVar := #[])
    (composites : Array Composite := #[]) (strings : Array StringData := #[]) : Program :=
  { target := "x86_64-linux", composites, enums := #[], globals, functions, strings }

def ok (p : Program) : Bool := (checkWellTyped t p).isOk

def pass (name : String) (p : Program) : TestCase :=
  { name, run := pure <| match checkWellTyped t p with
      | .ok () => none
      | .error err => some s!"expected to pass, got: {err}" }

def reject (name : String) (p : Program) : TestCase :=
  { name := s!"{name} (must fail)", run := pure <| match checkWellTyped t p with
      | .ok () => some "expected a checker failure"
      | .error _ => none }

/-! ## `int f(int x) { return x + 1; }` -/

def fType : FunType := .mk intT [intT] false true
def xPlus1 (k : ArithKind := .signed 32) : Expr :=
  e (.arith .add k (rd (local_ "x" intT)) (ic 1)) intT
def fWith (body : Array Stmt) (locals : Array LocalVar := #[]) (bind : Bool := true) : Program :=
  prog #[fn "f" fType #[param "x" intT] locals
    (some (.block (if bind then locals.map (·.name) else #[]) body))]
def addOne := fWith #[.ret (some (xPlus1))]

def addOneTests : List TestCase :=
  [pass "int f(int x) { return x + 1; }" addOne,
   reject "arithmetic tagged at the wrong width" (fWith #[.ret (some (xPlus1 (.signed 64)))]),
   reject "unsigned arithmetic on int" (fWith #[.ret (some (xPlus1 (.unsigned 32)))]),
   reject "missing lvalue conversion"
     (fWith #[.ret (some (e (.arith .add (.signed 32) (local_ "x" intT) (ic 1)) intT))]),
   reject "integer constant not representable" (fWith #[.ret (some (ic (2 ^ 31)))]),
   reject "return without a value in an int function" (fWith #[.ret none]),
   reject "return value of the wrong type" (fWith #[.ret (some (ic 1 longT))]),
   pass "x = 2" (fWith #[.expr (e (.assign (local_ "x" intT) (ic 2)) intT), .ret (some (ic 0))]),
   reject "rvalue assigned to"
     (fWith #[.expr (e (.assign (xPlus1) (ic 2)) intT), .ret (some (ic 0))]),
   reject "assignment to a const object"
     (fWith #[.expr (e (.assign (local_ "y" (.mk (.int .int) { const := true } none)) (ic 2)) intT),
              .ret (some (ic 0))] #[var "y" (.mk (.int .int) { const := true } none)]),
   pass "long y = x (assign conversion)"
     (fWith #[.expr (e (.assign (local_ "y" longT) (e (.conv .assign (rd (local_ "x" intT))) longT)) longT),
              .ret (some (ic 0))] #[var "y" longT]),
   reject "wrong conversion kind pair (integer promotion int to long)"
     (fWith #[.expr (e (.assign (local_ "y" longT) (e (.conv .intPromotion (rd (local_ "x" intT))) longT)) longT),
              .ret (some (ic 0))] #[var "y" longT]),
   reject "usual arithmetic conversion to a narrower type"
     (fWith #[.expr (e (.assign (local_ "c" charT) (e (.conv .usualArith (rd (local_ "x" intT))) charT)) charT),
              .ret (some (ic 0))] #[var "c" charT]),
   reject "reference to a local not in scope"
     (prog #[fn "f" fType #[param "x" intT] #[var "y" intT]
       (some (.block #[] #[.ret (some (rd (local_ "y" intT)))]))]),
   reject "duplicate local names"
     (fWith #[.ret (some (ic 0))] #[var "x" intT]),
   reject "break outside a loop" (fWith #[.break, .ret (some (ic 0))]),
   pass "break inside a loop" (fWith #[.while (ic 1) (.block #[] #[.break]), .ret (some (ic 0))]),
   reject "continue in a switch outside a loop"
     (fWith #[.switch (rd (local_ "x" intT)) (.block #[] #[.continue]), .ret (some (ic 0))])]

/-! ## Static initialisers -/

def gi (typed : StaticInit) (flat : Array DataItem) : GlobalInit := { typed := typed, flat := flat }

def gvar (name : String) (q : QualType) (init : Option GlobalInit) : GlobalVar :=
  { name, symbol := name, type := q, linkage := .external,
    status := if init.isSome then .definition else .tentative, threadLocal := false, align := 4,
    init, loc := pos }

def withGlobals (gs : Array GlobalVar) (cs : Array Composite := #[]) (strs : Array StringData := #[]) :
    Program := prog #[] gs cs strs

def gInt (flat : Array DataItem) (v : Int := 0x01020304) : Program :=
  withGlobals #[gvar "g" intT (some (gi (.scalar (ic v)) flat))]

/-- `struct P { int a; int b; }` -/
def pairS : Composite :=
  { tag := some "P", isUnion := false, size := 8, align := 4, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := intT, offset := 0 },
                 { name := some "b", type := intT, offset := 4 }] }
def gPair (typed : StaticInit) (flat : Array DataItem) : Program :=
  withGlobals #[gvar "s" (ty (.composite 0)) (some (gi typed flat))] #[pairS]

def gPtr (typed : Expr) (flat : Array DataItem) : Program :=
  withGlobals #[gvar "g" intT none, gvar "a" (ty (.array intT (.fixed 4))) none,
    gvar "p" (ptr intT) (some (gi (.scalar typed) flat))]

def addrG : Expr := e (.addrOf (lv (.var (.global "g")) intT)) (ptr intT)
/-- `&a[2]` -/
def addrA2 : Expr :=
  let a := lv (.var (.global "a")) (ty (.array intT (.fixed 4)))
  let dec := e (.conv .arrayDecay a) (ptr intT)
  e (.addrOf (lv (.deref (e (.ptrAdd dec (ic 2) 4 false) (ptr intT))) intT)) (ptr intT)

def strG (units : Array Nat) (n : Nat) (flat : Array DataItem) : Program :=
  withGlobals #[gvar "s" (ty (.array charT (.fixed n))) (some (gi (.string units) flat))]

def initTests : List TestCase :=
  [pass "int g = 0x01020304;" (gInt #[.int 4 0x01020304]),
   pass "int g = 0x01020304; as bytes" (gInt #[.int 1 4, .int 1 3, .int 1 2, .int 1 1]),
   reject "flat initialiser too short" (gInt #[.int 2 0x0304]),
   reject "flat initialiser too long" (gInt #[.int 4 0x01020304, .zeros 4]),
   reject "flat initialiser disagrees" (gInt #[.int 4 0x01020305]),
   reject "integer item of a bad width" (gInt #[.int 3 0x020304, .int 1 1]),
   pass "int g = -1;" (gInt #[.int 4 0xffffffff] (-1)),
   pass "struct P s = {0, 0};" (gPair (.struct #[.scalar (ic 0), .scalar (ic 0)]) #[.zeros 8]),
   pass "struct P s = {0};" (gPair (.struct #[.scalar (ic 0), .zero]) #[.zeros 8]),
   reject "unmerged zero runs" (gPair (.struct #[.scalar (ic 0), .scalar (ic 0)]) #[.zeros 4, .zeros 4]),
   reject "empty zero run" (gPair .zero #[.zeros 8, .zeros 0]),
   pass "struct P s = {1, 2};" (gPair (.struct #[.scalar (ic 1), .scalar (ic 2)]) #[.int 4 1, .int 4 2]),
   reject "struct initialiser with a missing member" (gPair (.struct #[.scalar (ic 1)]) #[.int 4 1, .zeros 4]),
   reject "struct initialiser members swapped" (gPair (.struct #[.scalar (ic 1), .scalar (ic 2)]) #[.int 4 2, .int 4 1]),
   pass "int *p = &g;" (gPtr addrG #[.addr "g" 0]),
   pass "int *p = &a[2];" (gPtr addrA2 #[.addr "a" 8]),
   reject "address with the wrong offset" (gPtr addrA2 #[.addr "a" 2]),
   reject "address of the wrong symbol" (gPtr addrG #[.addr "a" 0]),
   pass "int *p = 0;" (gPtr (e (.conv .nullToPointer (ic 0)) (ptr intT)) #[.zeros 8]),
   reject "null pointer from a nonzero constant" (gPtr (e (.conv .nullToPointer (ic 1)) (ptr intT)) #[.zeros 8]),
   pass "char s[4] = \"ab\";" (strG #[97, 98, 0] 4 #[.int 1 97, .int 1 98, .zeros 2]),
   reject "string initialiser too long for the array" (strG #[97, 98, 99, 100, 0] 4 #[.int 1 97, .int 1 98, .int 1 99, .int 1 100]),
   reject "unknown symbol in an address constant"
     (withGlobals #[gvar "p" (ptr intT) (some (gi (.scalar addrG) #[.addr "g" 0]))])]

/-! ## Bit-fields -/

/-- An `unsigned` bit-field member in a 4-byte unit. -/
def bf (n : String) (unitOffset bitPos width : Nat) (signed : Bool) : Member :=
  { name := some n, type := uintT, offset := 0,
    bitField := some { unitOffset := unitOffset, unitSize := 4, bitPos := bitPos, width := width,
                       signed := signed } }

/-- `struct S { unsigned a : 3; unsigned b : 5; int c; }` -/
def bitS : Composite :=
  { tag := some "S", isUnion := false, size := 8, align := 4, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[
      { name := some "a", type := uintT, offset := 0,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, signed := false } },
      { name := some "b", type := uintT, offset := 0,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 3, width := 5, signed := false } },
      { name := some "c", type := intT, offset := 4 }] }

def withMember (i : Nat) (m : Member) : Composite := { bitS with members := bitS.members.set! i m }

def sT := ty (.composite 0)
def gS (flat : Array DataItem) (cs : Array Composite := #[bitS]) : Program :=
  withGlobals #[gvar "s" sT (some (gi (.struct #[.scalar (ic 1 uintT), .scalar (ic 5 uintT),
    .scalar (ic 7)]) flat))] cs

/-- `unsigned get(struct S *p) { return p->b; }`, with the access built by `acc`. -/
def getB (acc : Expr → Expr) (cs : Array Composite := #[bitS]) (retT : QualType := uintT) : Program :=
  let p := rd (local_ "p" (ptr sT))
  prog #[fn "get" (.mk retT [ptr sT] false true) #[param "p" (ptr sT)] #[]
    (some (.block #[] #[.ret (some (rd (acc (lv (.deref p) sT))))]))] #[] cs

def bitTests : List TestCase :=
  [pass "struct S s = {1, 5, 7};" (gS #[.int 1 41, .zeros 3, .int 4 7]),
   reject "bit-field bytes wrong" (gS #[.int 1 40, .zeros 3, .int 4 7]),
   reject "bit-field layout outside the composite"
     (gS #[.int 1 41, .zeros 3, .int 4 7]
       #[withMember 1 (bf "b" 6 3 5 false)]),
   reject "bit-field signedness disagrees with its type"
     (gS #[.int 1 41, .zeros 3, .int 4 7]
       #[withMember 0 (bf "a" 0 0 3 true)]),
   pass "p->b" (getB fun s => lv (.bitField s 0 1) uintT),
   reject "bit-field read through a member node" (getB fun s => lv (.member s 0 1) uintT),
   pass "p->c" (getB (fun s => lv (.member s 0 2) intT) (retT := intT)),
   reject "ordinary member read through a bit-field node"
     (getB (fun s => lv (.bitField s 0 2) intT) (retT := intT)),
   reject "member index out of range" (getB fun s => lv (.bitField s 0 5) uintT),
   reject "composite reference out of range" (getB fun s => lv (.bitField s 3 1) uintT),
   reject "address of a bit-field"
     (let p := rd (local_ "p" (ptr sT))
      prog #[fn "get" (.mk (ptr uintT) [ptr sT] false true) #[param "p" (ptr sT)] #[]
        (some (.block #[] #[.ret (some (e (.addrOf (lv (.bitField (lv (.deref p) sT) 0 1) uintT)) (ptr uintT)))]))]
        #[] #[bitS])]

/-! ## Calls -/

def printfT : FunType := .mk intT [ptr constCharT] true true
def fmt : StringData := { symbol := ".str0", elem := .char, units := #[37, 100, 0] }
def fmtArg : Expr :=
  let s := lv (.stringLit ".str0") (ty (.array charT (.fixed 3)))
  e (.conv .pointerToPointer (e (.conv .arrayDecay s) (ptr charT))) (ptr constCharT)
def printfFn : Expr :=
  e (.conv .functionDecay (lv (.var (.global "printf")) (ty (.function printfT)))) (ptr (ty (.function printfT)))

/-- `void h(char c) { printf("%d", c); }` with the given arguments. -/
def callP (args : Array Expr) (ft : FunType := printfT) : Program :=
  prog #[fn "printf" printfT,
         fn "h" (.mk voidT [charT] false true) #[param "c" charT] #[]
           (some (.block #[] #[.expr (e (.call printfFn args ft) intT), .ret none]))]
    #[] #[] #[fmt]

def promotedC : Expr := e (.conv .defaultArgPromotion (rd (local_ "c" charT))) intT

def callTests : List TestCase :=
  [pass "printf(\"%d\", c)" (callP #[fmtArg, promotedC]),
   reject "variadic argument not promoted" (callP #[fmtArg, rd (local_ "c" charT)]),
   reject "too few arguments" (callP #[]),
   reject "argument of the wrong type" (callP #[promotedC, promotedC]),
   reject "recorded function type differs from the callee's"
     (callP #[fmtArg, promotedC] (.mk intT [ptr constCharT] false true)),
   reject "call of an undeclared symbol"
     (prog #[fn "h" (.mk voidT [charT] false true) #[param "c" charT] #[]
       (some (.block #[] #[.expr (e (.call printfFn #[fmtArg] printfT) intT), .ret none]))] #[] #[] #[fmt])]

/-! ## `switch`, labels and `goto` -/

def sw (body : Array Stmt) : Program :=
  fWith #[.switch (rd (local_ "x" intT)) (.block #[] body), .ret (some (ic 0))]

def jumpTests : List TestCase :=
  [pass "switch with cases"
     (sw #[.case 1 1 (.ret (some (ic 1))), .case 2 4 (.ret (some (ic 2))), .default (.ret (some (ic 0)))]),
   reject "duplicate case value"
     (sw #[.case 1 1 (.ret (some (ic 1))), .case 2 4 (.ret (some (ic 2))), .case 3 3 .null]),
   reject "two default labels" (sw #[.default .null, .default .null]),
   reject "case value not representable in the promoted type" (sw #[.case (2 ^ 40) (2 ^ 40) .null]),
   reject "case outside a switch" (fWith #[.case 1 1 .null, .ret (some (ic 0))]),
   pass "nested switch has its own cases"
     (sw #[.case 1 1 (.switch (rd (local_ "x" intT)) (.block #[] #[.case 1 1 .null])), .break]),
   pass "goto a label" (fWith #[.goto "L", .label "L" .null, .ret (some (ic 0))]),
   reject "goto a missing label" (fWith #[.goto "M", .label "L" .null, .ret (some (ic 0))]),
   reject "duplicate label" (fWith #[.label "L" .null, .label "L" .null, .ret (some (ic 0))]),
   pass "goto a label in a nested block" (fWith #[.goto "L", .block #[] #[.label "L" .null], .ret (some (ic 0))])]

/-! ## Statement expressions and compound literals -/

def seTests : List TestCase :=
  [pass "({ int y = x; y; })"
     (fWith #[.ret (some (e (.stmtExpr #["y"] #[.init "y" #[.store #[] (rd (local_ "x" intT))]]
        (some (rd (local_ "y" intT)))) intT))] #[var "y" intT] false),
   reject "statement expression local used outside it"
     (fWith #[.expr (e (.stmtExpr #["y"] #[] none) voidT), .ret (some (rd (local_ "y" intT)))]
       #[var "y" intT] false),
   reject "statement expression rebinding a local in scope"
     (fWith #[.expr (e (.stmtExpr #["y"] #[] none) voidT), .ret (some (ic 0))] #[var "y" intT]),
   reject "goto into a statement expression"
     (fWith #[.goto "L", .expr (e (.stmtExpr #[] #[.label "L" .null] none) voidT), .ret (some (ic 0))]),
   pass "compound literal (struct P){1, 2}.b"
     (prog #[fn "f" fType #[param "x" intT] #[var "cl" (ty (.composite 0))]
       (some (.block #["cl"] #[.ret (some (rd (lv (.member
         (lv (.compoundLit "cl" #[.store #[.member 0 0] (ic 1), .store #[.member 0 1] (ic 2)]) (ty (.composite 0)))
         0 1) intT)))]))] #[] #[pairS]),
   reject "compound literal store of the wrong type"
     (prog #[fn "f" fType #[param "x" intT] #[var "cl" (ty (.composite 0))]
       (some (.block #["cl"] #[.ret (some (rd (lv (.member
         (lv (.compoundLit "cl" #[.store #[.member 0 0] (ic 1 longT)]) (ty (.composite 0)))
         0 1) intT)))]))] #[] #[pairS])]

/-! ## Scale: large inputs pass without deep recursion or quadratic work -/

def scaleTests : List TestCase :=
  let nested (n : Nat) : Program :=
    let locals := (List.range n).toArray.map fun i => var s!"v{i}" intT
    let body := (List.range n).foldr (fun i s =>
      Stmt.block #[s!"v{i}"] #[.expr (e (.assign (local_ s!"v{i}" intT) (ic 1)) intT), s])
      (Stmt.ret (some (ic 0)))
    prog #[fn "f" fType #[param "x" intT] locals (some (.block #[] #[body]))]
  [pass "a 20000-case switch"
     (sw ((List.range 20000).toArray.map fun (i : Nat) => Stmt.case (i : Int) (i : Int) .null)),
   reject "a 20000-case switch with one duplicate"
     (sw (((List.range 20000).toArray.map fun (i : Nat) => Stmt.case (i : Int) (i : Int) .null).push
       (.case 12345 12345 .null))),
   pass "10000 nested blocks" (nested 10000),
   pass "an expression nested 10000 deep"
     (fWith #[.ret (some ((List.range 10000).foldl
       (fun acc _ => e (.arith .add (.signed 32) (rd (local_ "x" intT)) acc) intT) (ic 0)))]),
   pass "a 100000-byte string initialiser"
     (strG ((List.replicate 100000 97).toArray.push 0) 100001
       ((List.replicate 100000 (DataItem.int 1 97)).toArray.push (.zeros 1)))]

def suites : List (String × List TestCase) :=
  [("checker: int f(int x)", addOneTests), ("checker: static initialisers", initTests),
   ("checker: bit-fields", bitTests), ("checker: calls", callTests),
   ("checker: jumps", jumpTests), ("checker: statement expressions", seTests),
   ("checker: scale", scaleTests)]

end LeanCFrontendTests.CheckTests
