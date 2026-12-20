/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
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
def pos : SrcPos := { file := "t.c", line := 1, col := 1 }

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
def rd (x : Expr) : Expr := e (.conv .lvalue x false false []) x.ty.unqual
def ic (v : Int) (q : QualType := intT) : Expr := e (.intConst v) q
/-- A `double` bit pattern. -/
def fd (b : Nat) : FloatBits := .binary64 (BitVec.ofNat 64 b)
/-- A `float` bit pattern. -/
def ff (b : Nat) : FloatBits := .binary32 (BitVec.ofNat 32 b)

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
  e (.arith .add k (rd (local_ "x" intT)) (ic 1) false) intT
def fWith (body : Array Stmt) (locals : Array LocalVar := #[]) (bind : Bool := true) : Program :=
  prog #[fn "f" fType #[param "x" intT] locals
    (some (.block (if bind then locals.map (·.name) else #[]) body))]
def addOne := fWith #[.ret (some (xPlus1))]

def addOneTests : List TestCase :=
  [pass "int f(int x) { return x + 1; }" addOne,
   reject "arithmetic tagged at the wrong width" (fWith #[.ret (some (xPlus1 (.signed 64)))]),
   reject "unsigned arithmetic on int" (fWith #[.ret (some (xPlus1 (.unsigned 32)))]),
   reject "missing lvalue conversion"
     (fWith #[.ret (some (e (.arith .add (.signed 32) (local_ "x" intT) (ic 1) false) intT))]),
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
     (fWith #[.expr (e (.assign (local_ "y" longT) (e (.conv .assign (rd (local_ "x" intT)) false false []) longT)) longT),
              .ret (some (ic 0))] #[var "y" longT]),
   reject "wrong conversion kind pair (integer promotion int to long)"
     (fWith #[.expr (e (.assign (local_ "y" longT) (e (.conv .intPromotion (rd (local_ "x" intT)) false false []) longT)) longT),
              .ret (some (ic 0))] #[var "y" longT]),
   reject "usual arithmetic conversion to a narrower type"
     (fWith #[.expr (e (.assign (local_ "c" charT) (e (.conv .usualArith (rd (local_ "x" intT)) false false []) charT)) charT),
              .ret (some (ic 0))] #[var "c" charT]),
   reject "reference to a local not in scope"
     (prog #[fn "f" fType #[param "x" intT] #[var "y" intT]
       (some (.block #[] #[.ret (some (rd (local_ "y" intT)))]))]),
   reject "duplicate local names"
     (fWith #[.ret (some (ic 0))] #[var "x" intT]),
   pass "x >>= 1u computed in int"
     (fWith #[.expr (e (.compoundAssign .shr (.signed 32) (local_ "x" intT) (ic 1 uintT) intT
       .intPromotion .assign false) intT), .ret (some (ic 0))]),
   reject "x >>= 1u computed in unsigned int"
     (fWith #[.expr (e (.compoundAssign .shr (.unsigned 32) (local_ "x" intT) (ic 1 uintT) uintT
       .usualArith .assign false) intT), .ret (some (ic 0))]),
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
  let dec := e (.conv .arrayDecay a false false []) (ptr intT)
  e (.addrOf (lv (.deref (e (.ptrAdd dec (ic 2) 4 false) (ptr intT)) false) intT)) (ptr intT)

def strG (units : Array Nat) (n : Nat) (flat : Array DataItem) (el : QualType := charT) : Program :=
  withGlobals #[gvar "s" (ty (.array el (.fixed n))) (some (gi (.string units) flat))]

/-- `el s[n];` initialised in a function by `.string [] units count`. -/
def strL (el : QualType) (n : Nat) (units : Array Nat) (count : Nat) : Program :=
  prog #[fn "f" fType #[param "x" intT] #[var "s" (ty (.array el (.fixed n)))]
    (some (.block #["s"] #[.init "s" #[.string #[] units count], .ret (some (ic 0))]))]

/-- `c ? &g : &a[2]` -/
def condAddr (c : Expr) : Expr := e (.cond c addrG addrA2) (ptr intT)

/-- `const int *q = ...;` and `int *p = q;` -/
def gNamed (qInit : StaticInit) (qConst : Bool) (flat : Array DataItem) : Program :=
  let qT : QualType := if qConst then .mk (.pointer intT) { const := true } none else ptr intT
  let qFlat : Array DataItem := match qInit with
    | .scalar _ => #[.addr "g" 0]
    | _ => #[.zeros 8]
  withGlobals #[gvar "g" intT none, gvar "a" (ty (.array intT (.fixed 4))) none,
    gvar "q" qT (some (gi qInit qFlat)),
    gvar "p" (ptr intT) (some (gi (.scalar (e (.conv .lvalue (lv (.var (.global "q")) qT) false false []) (ptr intT))) flat))]

def boolT : QualType := ty (.int .bool)

/-- `_Bool b = (_Bool) x;` for a pointer `x`, with `g` thread-local or weak
and undefined as asked. -/
def gBool (x : Expr) (flat : Array DataItem) (tls weak : Bool := false) : Program :=
  let g := gvar "g" intT none
  let g := if weak then { g with status := .declaration, attrs := { weak := true } }
    else { g with threadLocal := tls }
  withGlobals #[g, gvar "a" (ty (.array intT (.fixed 4))) none,
    { gvar "b" boolT (some (gi (.scalar (e (.conv .toBool x true false []) boolT)) flat)) with align := 1 }]

/-- `struct { _Bool f : 1; } s = { (_Bool) x };` -/
def gBoolBit (x : Expr) (flat : Array DataItem) : Program :=
  let c : Composite :=
    { tag := some "B", isUnion := false, size := 1, align := 1, complete := true,
      hasFlexibleArray := false, packed := false,
      members := #[{ name := some "f", type := boolT, offset := 0,
                     bitField := some { unitOffset := 0, unitSize := 1, bitPos := 0, width := 1,
                                        signed := false } }] }
  withGlobals #[gvar "g" intT none,
    { gvar "s" (ty (.composite 0)) (some (gi (.struct #[.scalar (e (.conv .toBool x true false []) boolT)]) flat))
      with align := 1 }] #[c]

def nullP : Expr := e (.conv .nullToPointer (ic 0) false false []) (ptr intT)

def initTests : List TestCase :=
  [pass "_Bool b = (_Bool)&a[2];" (gBool addrA2 #[.int 1 1]),
   pass "_Bool b = (_Bool)(int *)0;" (gBool nullP #[.zeros 1]),
   pass "_Bool b = (_Bool)((int *)0 + 1);" (gBool (e (.ptrAdd nullP (ic 1) 4 false) (ptr intT)) #[.int 1 1]),
   reject "_Bool b = (_Bool)&a[2]; as 0" (gBool addrA2 #[.zeros 1]),
   reject "_Bool b = (_Bool)(int *)0; as 1" (gBool nullP #[.int 1 1]),
   reject "_Bool b = (_Bool)&g; g thread-local" (gBool addrG #[.int 1 1] (tls := true)),
   reject "_Bool b = (_Bool)&g; g weak and undefined" (gBool addrG #[.int 1 1] (weak := true)),
   reject "_Bool b = (_Bool)g; not a pointer constant"
     (gBool (e (.conv .lvalue (lv (.var (.global "g")) intT) false false []) intT) #[.int 1 1]),
   pass "_Bool b = (_Bool)(&g ? &a[2] : &g);" (gBool (e (.cond addrG addrA2 addrG) (ptr intT)) #[.int 1 1]),
   reject "_Bool b = (_Bool)(&g ? &a[2] : &g); g thread-local, in the condition only"
     (gBool (e (.cond addrG addrA2 addrG) (ptr intT)) #[.int 1 1] (tls := true)),
   reject "int *p = &g ? &a[2] : &g; g thread-local, in the condition only"
     (withGlobals #[{ gvar "g" intT none with threadLocal := true }, gvar "a" (ty (.array intT (.fixed 4))) none,
       gvar "p" (ptr intT) (some (gi (.scalar (e (.cond addrG addrA2 addrG) (ptr intT))) #[.addr "a" 8]))]),
   pass "struct { _Bool f : 1; } s = { (_Bool)&g };" (gBoolBit addrG #[.int 1 1]),
   reject "struct { _Bool f : 1; } s = { (_Bool)&g }; as 0" (gBoolBit addrG #[.zeros 1]),
   pass "int *p = 1 ? &g : &a[2];" (gPtr (condAddr (ic 1)) #[.addr "g" 0]),
   pass "int *p = 0 ? &g : &a[2];" (gPtr (condAddr (ic 0)) #[.addr "a" 8]),
   reject "conditional address constant, the other arm" (gPtr (condAddr (ic 1)) #[.addr "a" 8]),
   pass "int *p = 0.5 ? &g : &a[2];"
     (gPtr (condAddr (e (.floatConst (fd 0x3FE0000000000000)) (ty (.float .double)))) #[.addr "g" 0]),
   pass "int *p = -0.0 ? &g : &a[2];"
     (gPtr (condAddr (e (.floatConst (fd 0x8000000000000000)) (ty (.float .double)))) #[.addr "a" 8]),
   reject "int *p = -0.0 ? &g : &a[2]; selecting the first arm"
     (gPtr (condAddr (e (.floatConst (fd 0x8000000000000000)) (ty (.float .double)))) #[.addr "g" 0]),
   reject "conditional address constant, a condition that is not constant"
     (gPtr (condAddr (rd (lv (.var (.global "g")) intT))) #[.addr "g" 0]),
   pass "int *const q = &g; int *p = q;" (gNamed (.scalar addrG) true #[.addr "g" 0]),
   pass "int *const q = 0; int *p = q;" (gNamed .zero true #[.zeros 8]),
   reject "named constant that is not const" (gNamed (.scalar addrG) false #[.addr "g" 0]),
   reject "named constant with the wrong value" (gNamed .zero true #[.addr "g" 0]),
   pass "int *p = (void *)((unsigned __int128)1 << 64) ? &g : &a[2]; (a null condition)"
     (gPtr (condAddr (e (.conv .intToPointer (ic (2 ^ 64) (ty (.int .uint128))) false false []) (ptr voidT))) #[.addr "a" 8]),
   reject "an integer-valued pointer tested before narrowing to pointer width"
     (gPtr (condAddr (e (.conv .intToPointer (ic (2 ^ 64) (ty (.int .uint128))) false false []) (ptr voidT))) #[.addr "g" 0]),
   pass "typeof(nullptr) y = 1 ? nullptr : nullptr;"
     (withGlobals #[gvar "y" (ty .nullptr) (some (gi (.scalar (e (.cond (ic 1) (ic 0 (ty .nullptr))
       (ic 0 (ty .nullptr))) (ty .nullptr))) #[.zeros 8]))]),
   pass "int *p = (int *)0 + 2;"
     (gPtr (e (.ptrAdd (e (.conv .nullToPointer (ic 0) false false []) (ptr intT)) (ic 2) 4 false) (ptr intT)) #[.int 8 8]),
   pass "int g = 0x01020304;" (gInt #[.int 4 0x01020304]),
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
   pass "int *p = 0;" (gPtr (e (.conv .nullToPointer (ic 0) false false []) (ptr intT)) #[.zeros 8]),
   reject "null pointer from a nonzero constant" (gPtr (e (.conv .nullToPointer (ic 1) false false []) (ptr intT)) #[.zeros 8]),
   pass "char s[4] = \"ab\";" (strG #[97, 98, 0] 4 #[.int 1 97, .int 1 98, .zeros 2]),
   pass "int s[2] = L\"a\";" (strG #[97, 0] 2 #[.int 4 97, .zeros 4] intT),
   reject "a string initialising a _Bool array" (strG #[97, 0] 2 #[.int 1 97, .zeros 1] (ty (.int .bool))),
   reject "a code unit that does not fit the element" (strG #[300, 0] 2 #[.int 1 44, .zeros 1]),
   pass "char s[2] = \"a\"; in a function" (strL charT 2 #[97, 0] 2),
   pass "unsigned short s[2] = u\"a\"; in a function" (strL (ty (.int .ushort)) 2 #[97, 0] 2),
   reject "a string initialising a _Bool array in a function" (strL (ty (.int .bool)) 2 #[97, 0] 2),
   reject "a string initialising a long array in a function" (strL (ty (.int .long)) 2 #[97, 0] 2),
   reject "a code unit that does not fit the element in a function" (strL charT 2 #[300, 0] 2),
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

/-- `bitS` with an unnamed zero-width bit-field `int : 0` as member 3. -/
def bitZ : Composite :=
  let z : Member :=
    { name := none, type := uintT, offset := 4,
      bitField := some { unitOffset := 4, unitSize := 0, bitPos := 0, width := 0, signed := false } }
  { bitS with members := bitS.members.push z }

def sT := ty (.composite 0)
def gS (flat : Array DataItem) (cs : Array Composite := #[bitS]) : Program :=
  withGlobals #[gvar "s" sT (some (gi (.struct #[.scalar (ic 1 uintT), .scalar (ic 5 uintT),
    .scalar (ic 7)]) flat))] cs

/-- `unsigned get(struct S *p) { return p->b; }`, with the access built by `acc`. -/
def getB (acc : Expr → Expr) (cs : Array Composite := #[bitS]) (retT : QualType := uintT) : Program :=
  let p := rd (local_ "p" (ptr sT))
  prog #[fn "get" (.mk retT [ptr sT] false true) #[param "p" (ptr sT)] #[]
    (some (.block #[] #[.ret (some (rd (acc (lv (.deref p false) sT))))]))] #[] cs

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
   pass "p->b with a zero-width bit-field in the composite"
     (getB (fun s => lv (.bitField s 0 1) uintT) #[bitZ]),
   reject "a read of a zero-width bit-field" (getB (fun s => lv (.bitField s 0 3) uintT) #[bitZ]),
   reject "a store to a zero-width bit-field"
     (prog #[fn "f" fType #[param "x" intT] #[var "s" sT]
       (some (.block #["s"] #[.init "s" #[.store #[.member 0 3] (ic 0 uintT)], .ret (some (ic 0))]))]
       #[] #[bitZ]),
   reject "composite reference out of range" (getB fun s => lv (.bitField s 3 1) uintT),
   reject "address of a bit-field"
     (let p := rd (local_ "p" (ptr sT))
      prog #[fn "get" (.mk (ptr uintT) [ptr sT] false true) #[param "p" (ptr sT)] #[]
        (some (.block #[] #[.ret (some (e (.addrOf (lv (.bitField (lv (.deref p false) sT) 0 1) uintT)) (ptr uintT)))]))]
        #[] #[bitS])]

/-! ## Calls -/

def printfT : FunType := .mk intT [ptr constCharT] true true
def fmt : StringData := { symbol := ".str0", elem := .char, units := #[37, 100, 0] }
def fmtArg : Expr :=
  let s := lv (.stringLit ".str0") (ty (.array charT (.fixed 3)))
  e (.conv .pointerToPointer (e (.conv .arrayDecay s false false []) (ptr charT)) false false []) (ptr constCharT)
def printfFn : Expr :=
  e (.conv .functionDecay (lv (.var (.global "printf")) (ty (.function printfT))) false false []) (ptr (ty (.function printfT)))

/-- `void h(char c) { printf("%d", c); }` with the given arguments. -/
def callP (args : Array Expr) (ft : FunType := printfT) (generated := false) : Program :=
  prog #[fn "printf" printfT,
         fn "h" (.mk voidT [charT] false true) #[param "c" charT] #[]
           (some (.block #[] #[.expr (e (.call printfFn args ft generated) intT), .ret none]))]
    #[] #[] #[fmt]

def promotedC : Expr := e (.conv .defaultArgPromotion (rd (local_ "c" charT)) false false []) intT

def callTests : List TestCase :=
  [pass "printf(\"%d\", c)" (callP #[fmtArg, promotedC]),
   reject "variadic argument not promoted" (callP #[fmtArg, rd (local_ "c" charT)]),
   reject "a generated call of a function that is not a libatomic helper (#228)"
     (callP #[fmtArg, promotedC] (generated := true)),
   reject "a void variadic argument" (callP #[fmtArg, e (.conv .toVoid (ic 0) false false []) voidT]),
   reject "too few arguments" (callP #[]),
   reject "argument of the wrong type" (callP #[promotedC, promotedC]),
   reject "recorded function type differs from the callee's"
     (callP #[fmtArg, promotedC] (.mk intT [ptr constCharT] false true)),
   reject "call of an undeclared symbol"
     (prog #[fn "h" (.mk voidT [charT] false true) #[param "c" charT] #[]
       (some (.block #[] #[.expr (e (.call printfFn #[fmtArg] printfT false) intT), .ret none]))] #[] #[] #[fmt])]

/-! ## Bit-field promotion by width (6.3.1.1p2, as GCC) -/

def ulongT := ty (.int .ulong)
def ullT := ty (.int .ullong)

/-- `struct B { unsigned a : 3; unsigned long w : 32; unsigned long long x : 40; }` -/
def bitB : Composite :=
  { tag := some "B", isUnion := false, size := 16, align := 8, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[
      { name := some "a", type := uintT, offset := 0,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 3, signed := false } },
      { name := some "w", type := ulongT, offset := 0,
        bitField := some { unitOffset := 0, unitSize := 8, bitPos := 3, width := 32, signed := false } },
      { name := some "x", type := ullT, offset := 8,
        bitField := some { unitOffset := 8, unitSize := 8, bitPos := 0, width := 40, signed := false } }] }

def bT := ty (.composite 0)
def bAt (i : Nat) (q : QualType) : Expr :=
  lv (.bitField (lv (.deref (rd (local_ "p" (ptr bT))) false) bT) 0 i) q
def bA := bAt 0 uintT
def bW := bAt 1 ulongT
def bX := bAt 2 ullT

/-- `void h(struct B *p) { ss; }` (with `printf` and its format string). -/
def onB (ss : Array Stmt) : Program :=
  prog #[fn "printf" printfT,
         fn "h" (.mk voidT [ptr bT] false true) #[param "p" (ptr bT)] #[]
           (some (.block #[] (ss.push (.ret none))))]
    #[] #[bitB] #[fmt]

/-- `printf("%d", arg);` -/
def printArg (arg : Expr) : Stmt := .expr (e (.call printfFn #[fmtArg, arg] printfT false) intT)
def promoteArg (x : Expr) (q : QualType) : Stmt := printArg (e (.conv .defaultArgPromotion (rd x) false false []) q)
def exprS (n : ExprNode) (q : QualType) : Stmt := .expr (e n q)

/-- `int h(void) { return make().a + 1; }` for `struct B make(void);`, with
the read of the bit-field of the rvalue promoted to `q`. -/
def rvalueBitField (q : QualType) (k : ArithKind) : Program :=
  let mk : FunType := .mk bT [] false true
  let call := e (.call (e (.conv .functionDecay (lv (.var (.global "make")) (ty (.function mk))) false false [])
    (ptr (ty (.function mk)))) #[] mk false) bT
  let rd := e (.bitField call 0 0) uintT
  prog #[fn "make" mk,
         fn "h" (.mk q [] false true) #[] #[]
           (some (.block #[] #[.ret (some (e (.arith .add k (e (.conv .intPromotion rd false false []) q) (ic 1 q) false) q))]))]
    #[] #[bitB]

def bitPromotionTests : List TestCase :=
  [pass "printf(\"%d\", p->a): unsigned : 3 promotes to int" (onB #[promoteArg bA intT]),
   reject "printf(\"%u\", p->a) without the promotion to int" (onB #[printArg (rd bA)]),
   reject "unsigned : 3 promoted as its declared type"
     (onB #[exprS (.conv .intPromotion (rd bA) false false []) uintT]),
   reject "unsigned : 3 promoted to unsigned int as a variadic argument"
     (onB #[promoteArg bA uintT]),
   reject "p->a + 1u without the promotion to int"
     (onB #[exprS (.arith .add (.unsigned 32) (rd bA) (ic 1 uintT) false) uintT]),
   reject "p->a < 1u without the promotion to int"
     (onB #[exprS (.cmp .lt (.unsigned 32) (rd bA) (ic 1 uintT) false) intT]),
   pass "printf(\"%u\", p->w): unsigned long : 32 promoted to unsigned int as a variadic argument"
     (onB #[promoteArg bW uintT]),
   pass "printf(\"%u\", p->w): unsigned long : 32 promotes to unsigned int" (onB #[promoteArg bW uintT]),
   reject "unsigned long : 32 promoted to int" (onB #[promoteArg bW intT]),
   reject "unsigned long long : 40 promoted to int" (onB #[promoteArg bX intT]),
   pass "make().a + 1: a bit-field of an rvalue promotes to int" (rvalueBitField intT (.signed 32)),
   reject "make().a + 1 computed in unsigned int" (rvalueBitField uintT (.unsigned 32)),
   pass "p->a + 1 in int"
     (onB #[exprS (.arith .add (.signed 32) (e (.conv .intPromotion (rd bA) false false []) intT) (ic 1) false) intT]),
   pass "p->w promotes to unsigned int" (onB #[exprS (.conv .intPromotion (rd bW) false false []) uintT]),
   reject "unsigned long long : 40 promoted to unsigned int"
     (onB #[exprS (.conv .intPromotion (rd bX) false false []) uintT]),
   pass "p->a++ computed in int" (onB #[exprS (.incDec false true bA (.signed 32) intT false) uintT]),
   -- (A bit-field's value promotes by its width, and `++` computes there.)
   reject "p->a++ computed in unsigned int"
     (onB #[exprS (.incDec false true bA (.unsigned 32) uintT false) uintT]),
   reject "p->x++ computed in unsigned long long"
     (onB #[exprS (.incDec false true bX (.unsigned 64) ullT false) ullT]),
   pass "p->x++ computed in the 40-bit type"
     (onB #[exprS (.incDec false true bX (.unsigned 40) (ty (.int (.bits false 40))) false) ullT]),
   reject "p->x++ computed in int" (onB #[exprS (.incDec false true bX (.signed 32) intT false) ullT]),
   pass "p->a += 9 computed in int"
     (onB #[exprS (.compoundAssign .add (.signed 32) bA (ic 9) intT .usualArith .assign false) uintT]),
   pass "p->a <<= 1 computed in int"
     (onB #[exprS (.compoundAssign .shl (.signed 32) bA (ic 1) intT .intPromotion .assign false) uintT]),
   pass "p->w += 1u computed in unsigned int"
     (onB #[exprS (.compoundAssign .add (.unsigned 32) bW (ic 1 uintT) uintT .usualArith .assign false) ulongT]),
   reject "p->x += 1 computed in int"
     (onB #[exprS (.compoundAssign .add (.signed 32) bX (ic 1) intT .usualArith .assign false) ullT])]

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
   pass "a block-local y"
     (fWith #[.block #["y"] #[.init "y" #[.store #[] (ic 1)]], .ret (some (ic 0))] #[var "y" intT] false),
   pass "int y; in a block"
     (fWith #[.block #["y"] #[.init "y" #[]], .ret (some (ic 0))] #[var "y" intT] false),
   reject "a declaration of the parameter x"
     (fWith #[.init "x" #[], .ret (some (ic 0))]),
   reject "an initialisation of the parameter x"
     (fWith #[.init "x" #[.store #[] (ic 1)], .ret (some (ic 0))]),
   reject "a declaration of y in a block that is not y's"
     (fWith #[.block #["y"] #[.block #[] #[.init "y" #[]]], .ret (some (ic 0))] #[var "y" intT] false),
   pass "int y; in a statement expression"
     (fWith #[.expr (e (.stmtExpr #["y"] #[.init "y" #[]] none) voidT), .ret (some (ic 0))]
       #[var "y" intT] false),
   reject "one local bound by two sibling blocks"
     (fWith #[.block #["y"] #[.init "y" #[.store #[] (ic 1)]], .block #["y"] #[.init "y" #[.store #[] (ic 2)]],
       .ret (some (ic 0))] #[var "y" intT] false),
   reject "one local bound by two sibling statement expressions"
     (fWith #[.expr (e (.stmtExpr #["y"] #[] none) voidT), .expr (e (.stmtExpr #["y"] #[] none) voidT),
       .ret (some (ic 0))] #[var "y" intT] false),
   pass "a label in a statement expression"
     (fWith #[.expr (e (.stmtExpr #[] #[.label "L" .null] none) voidT), .ret (some (ic 0))]),
   reject "one label in two sibling statement expressions"
     (fWith #[.expr (e (.stmtExpr #[] #[.label "L" .null] none) voidT),
       .expr (e (.stmtExpr #[] #[.label "L" .null] none) voidT), .ret (some (ic 0))]),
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

def mkStruct (tag : String) (size : Nat) (members : Array Member) : Composite :=
  { tag := some tag, isUnion := false, size, align := 4, complete := true,
    hasFlexibleArray := false, packed := false, members }

def mem (n : String) (q : QualType) (off : Nat) : Member := { name := some n, type := q, offset := off }

/-- `struct S0 { int a; }` and `struct Sk { struct Sk-1 x, y; }` for
`k < n`: each composite is reached through 2^k member paths. `a` has type
`aT`. -/
def doublingComposites (n : Nat) (aT : QualType := intT) : Array Composite :=
  (List.range (n - 1)).foldl (fun cs i =>
      let k := i + 1
      let sz := 4 * 2 ^ k
      cs.push (mkStruct s!"S{k}" sz
        #[mem "x" (ty (.composite (k - 1))) 0, mem "y" (ty (.composite (k - 1))) (sz / 2)]))
    #[mkStruct "S0" 4 #[mem "a" aT 0]]

/-- `s = s` for a local `s` of the outermost of `doublingComposites n`. -/
def assignDoubling (n : Nat) (aT : QualType := intT) : Program :=
  let T := ty (.composite (n - 1))
  prog #[fn "f" fType #[param "x" intT] #[var "s" T]
    (some (.block #["s"] #[.expr (e (.assign (local_ "s" T) (rd (local_ "s" T))) T),
      .ret (some (ic 0))]))] #[] (doublingComposites n aT)

def constDeep : Program := assignDoubling 61 (.mk (.int .int) { const := true } none)

/-- `union U0 { aT a; }` and `union Uk { union Uk-1 x; }` for `k < n`. -/
def unionChain (n : Nat) (aT : QualType) : Array Composite :=
  (List.range (n - 1)).foldl (fun cs i =>
      cs.push { mkStruct s!"U{i + 1}" 4 #[mem "x" (ty (.composite i)) 0] with isUnion := true })
    #[{ mkStruct "U0" 4 #[mem "a" aT 0] with isUnion := true }]

/-- `s = s` for a local `s` of the outermost of the composites `cs`. -/
def assignOuter (cs : Array Composite) : Program :=
  let T := ty (.composite (cs.size - 1))
  prog #[fn "f" fType #[param "x" intT] #[var "s" T]
    (some (.block #["s"] #[.expr (e (.assign (local_ "s" T) (rd (local_ "s" T))) T),
      .ret (some (ic 0))]))] #[] cs

def compositeScaleTests : List TestCase :=
  [pass "struct assignment through 2^60 member paths" (assignDoubling 61),
   reject "struct assignment with a const member 60 levels down" constDeep,
   pass "union assignment through a chain of 20000 unions" (assignOuter (unionChain 20000 intT)),
   reject "union assignment with a const member 20000 unions down"
     (assignOuter (unionChain 20000 (.mk (.int .int) { const := true } none))),
   pass "struct S { struct S *p; }"
     (prog #[] #[] #[mkStruct "S" 8 #[mem "p" (ptr (ty (.composite 0))) 0]]),
   reject "struct S { struct S s; }"
     (prog #[] #[] #[mkStruct "S" 8 #[mem "s" (ty (.composite 0)) 0]]),
   reject "struct S { struct T t[1]; } and struct T { struct S s; }"
     (prog #[] #[] #[mkStruct "S" 8 #[mem "t" (ty (.array (ty (.composite 1)) (.fixed 1))) 0],
       mkStruct "T" 8 #[mem "s" (ty (.composite 0)) 0]])]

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
       (fun acc _ => e (.arith .add (.signed 32) (rd (local_ "x" intT)) acc false) intT) (ic 0)))]),
   pass "a 100000-byte string initialiser"
     (strG ((List.replicate 100000 97).toArray.push 0) 100001
       ((List.replicate 100000 (DataItem.int 1 97)).toArray.push (.zeros 1)))]

/-! ## Forms from real code: null pointer constants, constant expressions,
`__func__`, references before a redeclaration, symbols -/

def fpT : QualType := ptr (ty (.function fType))
/-- `(void *)v` as the elaborator builds it. -/
def voidNull (v : Int) : Expr := e (.conv .nullToPointer (ic v) false false []) (ptr voidT)
def gFp (typed : Expr) (flat : Array DataItem) : Program :=
  withGlobals #[gvar "fp" fpT (some (gi (.scalar typed) flat))]

/-- `&a[i]` for an index expression `i`. -/
def addrAIdx (i : Expr) : Expr :=
  let a := lv (.var (.global "a")) (ty (.array intT (.fixed 4)))
  let dec := e (.conv .arrayDecay a false false []) (ptr intT)
  e (.addrOf (lv (.deref (e (.ptrAdd dec i 4 false) (ptr intT)) false) intT)) (ptr intT)
def onePlusOne : Expr := e (.arith .add (.signed 32) (ic 1) (ic 1) false) intT
def oneOrTwo : Expr := e (.arith .bitOr (.signed 32) (ic 1) (ic 2) false) intT

/-- `const char *name(void) { return __func__; }`, with `__func__` of
element type `el`. -/
def funcName (el : QualType) : Program :=
  let s := lv (.stringLit ".str0") (ty (.array el (.fixed 5)))
  prog #[fn "name" (.mk (ptr constCharT) [] false true) #[] #[]
      (some (.block #[] #[.ret (some (e (.conv .pointerToPointer
        (e (.conv .arrayDecay s false false []) (ptr el)) false false []) (ptr constCharT)))]))]
    #[] #[] #[{ symbol := ".str0", elem := .char, units := #[110, 97, 109, 101, 0] }]

/-- `int a[3];` (final type) referred to as `int a[]` in
`int *h(void) { return a; }`: the reference has the type visible then. -/
def lateArray (refElem : QualType) : Program :=
  let a := lv (.var (.global "a")) (ty (.array refElem .incomplete))
  prog #[fn "h" (.mk (ptr refElem) [] false true) #[] #[]
      (some (.block #[] #[.ret (some (e (.conv .arrayDecay a false false []) (ptr refElem)))]))]
    #[gvar "a" (ty (.array intT (.fixed 3))) none]

/-- `int f(int);` (final type) referred to as `int f()` in
`int (*h(void))() { return f; }`. -/
def lateFunction (ref : FunType) : Program :=
  let fr := lv (.var (.global "f")) (ty (.function ref))
  prog #[fn "f" fType,
         fn "h" (.mk (ptr (ty (.function ref))) [] false true) #[] #[]
           (some (.block #[] #[.ret (some (e (.conv .functionDecay fr false false []) (ptr (ty (.function ref)))))]))]

def dupSymbol : TestCase :=
  { name := "a duplicate symbol is named", run := pure <|
      match checkWellTyped t (withGlobals #[gvar "g" intT none, gvar "g" intT none]) with
      | .ok () => some "expected a checker failure"
      | .error err => if ((toString err).splitOn "'g'").length > 1 then none
        else some s!"the message does not name the symbol: {err}" }

/-- `(int)v` for a `double` constant of bits `b`. -/
def castD (b : Nat) (q : QualType := intT) : Expr := e (.conv .cast (e (.floatConst (fd b)) (ty (.float .double))) true false []) q
/-- The bits of 0.5, 1.5 and -2.5 as `double`. -/
def d05 : Nat := 0x3FE0000000000000
def d15 : Nat := 0x3FF8000000000000
def dm25 : Nat := 0xC004000000000000

/-- `int *f(void) { return v; }` with `v` converted as a null pointer constant. -/
def retNull (v : Expr) : Program :=
  prog #[fn "f" (.mk (ptr intT) [] false true) #[] #[]
    (some (.block #[] #[.ret (some (e (.conv .nullToPointer v false false []) (ptr intT)))]))]

/-- `retNull v`, with a global `int g`. -/
def retNullG (v : Expr) : Program := { retNull v with globals := #[gvar "g" intT none] }
def readG : Expr := rd (lv (.var (.global "g")) intT)

def unevaluatedTests : List TestCase :=
  [pass "0 && (1 / 0) is a null pointer constant"
     (retNullG (e (.logAnd (ic 0) (e (.arith .div (.signed 32) (ic 1) (ic 0) false) intT)) intT)),
   reject "0 && g reads an object" (retNullG (e (.logAnd (ic 0) readG) intT)),
   reject "1 || g reads an object" (retNullG (e (.logNot (e (.logOr (ic 1) readG) intT)) intT)),
   reject "1 ? 0 : g reads an object" (retNullG (e (.cond (ic 1) (ic 0) readG) intT)),
   reject "0 ? g : 0 reads an object" (retNullG (e (.cond (ic 0) readG (ic 0)) intT))]

def floatCastTests : List TestCase :=
  [pass "int *f(void) { return (int)0.5; }" (retNull (castD d05)),
   reject "(int)1.5 is not a null pointer constant" (retNull (castD d15)),
   reject "a floating operand of an integer constant that is not a cast's (#77)"
     (retNull (e (.conv .cast (e (.floatConst (fd d05)) (ty (.float .double))) false false []) intT)),
   reject "a floating constant converted implicitly is not an integer constant expression"
     (retNull (e (.conv .assign (e (.floatConst (fd d05)) (ty (.float .double))) false false []) intT)),
   pass "int *p = &a[(int)1.5];" (gPtr (addrAIdx (castD d15)) #[.addr "a" 4]),
   reject "int *p = &a[(int)1.5]; at the rounded offset" (gPtr (addrAIdx (castD d15)) #[.addr "a" 8]),
   pass "int *p = &a[(int)-2.5 + 3];"
     (gPtr (addrAIdx (e (.arith .add (.signed 32) (castD dm25) (ic 3) false) intT)) #[.addr "a" 4]),
   reject "(unsigned)-2.5 is undefined"
     (gPtr (addrAIdx (castD dm25 uintT)) #[.addr "a" 0])]

/-- `int f(void) { return nullptr op nullptr; }`, compared with tag `pointer`. -/
def cmpNull (op : CmpOp) : Program :=
  let n := ic 0 (ty .nullptr)
  prog #[fn "f" (.mk intT [] false true) #[] #[]
    (some (.block #[] #[.ret (some (e (.cmp op .pointer n n false) intT))]))]

/-- `int f(int (*p)[1], q) { return p - q; }` for `q` of type `qT`. -/
def ptrDiffArr (qT : QualType) : Program :=
  let pT := ptr (ty (.array intT (.fixed 1)))
  prog #[fn "f" (.mk intT [pT, qT] false true) #[param "p" pT, param "q" qT] #[]
    (some (.block #[] #[.ret (some (e (.conv .assign
      (e (.ptrDiff (rd (local_ "p" pT)) (rd (local_ "q" qT)) 4) longT) false false []) intT))]))]

def ptrDiffTests : List TestCase :=
  [pass "int (*p)[1] - int (*q)[1]" (ptrDiffArr (ptr (ty (.array intT (.fixed 1))))),
   reject "int (*p)[1] - int (*q)[]: the right pointee is incomplete"
     (ptrDiffArr (ptr (ty (.array intT .incomplete))))]

def nullptrCmpTests : List TestCase :=
  [pass "nullptr == nullptr" (cmpNull .eq), pass "nullptr != nullptr" (cmpNull .ne),
   reject "nullptr < nullptr" (cmpNull .lt)]

def typedefTests : List TestCase :=
  [pass "typedef struct P T;" { withGlobals #[] #[pairS] with typedefs := #[("T", ty (.composite 0))] },
   reject "a typedef of a missing composite"
     { withGlobals #[] with typedefs := #[("T", ty (.composite 999))] }]

def realCodeTests : List TestCase :=
  [pass "int (*fp)(int) = (void *)0;" (gFp (e (.conv .nullToPointer (voidNull 0) false false []) fpT) #[.zeros 8]),
   pass "int (*fp)(int) = (void *)1;, converted as a pointer"
     (gFp (e (.conv .pointerToPointer (e (.conv .intToPointer (ic 1) false false []) (ptr voidT)) false false []) fpT) #[.int 1 1, .zeros 7]),
   reject "(void *)1 is not a null pointer constant"
     (gFp (e (.conv .nullToPointer (e (.conv .intToPointer (ic 1) false false []) (ptr voidT)) false false []) fpT) #[.zeros 8]),
   reject "(int *)0 is not a null pointer constant"
     (gFp (e (.conv .nullToPointer (e (.conv .nullToPointer (ic 0) false false []) (ptr intT)) false false []) fpT) #[.zeros 8]),
   pass "int *p = &a[1 + 1];" (gPtr (addrAIdx onePlusOne) #[.addr "a" 8]),
   reject "int *p = &a[1 + 1]; at the wrong offset" (gPtr (addrAIdx onePlusOne) #[.addr "a" 4]),
   pass "int *p = (int *)(1 | 2);"
     (gPtr (e (.conv .intToPointer oneOrTwo false false []) (ptr intT)) #[.int 1 3, .zeros 7]),
   reject "int *p = (int *)(1 | 2); with the wrong value"
     (gPtr (e (.conv .intToPointer oneOrTwo false false []) (ptr intT)) #[.int 1 2, .zeros 7]),
   pass "__func__ (const char elements)" (funcName constCharT),
   pass "a string literal (char elements)" (funcName charT),
   reject "a string literal with volatile elements"
     (funcName (.mk (.int .char) { volatile := true } none)),
   pass "reference to int a[] completed later as int a[3]" (lateArray intT),
   reject "reference to an array of an incompatible type" (lateArray longT),
   pass "reference to int f() declared later as int f(int)" (lateFunction (.mk intT [] false false)),
   reject "reference to a function of an incompatible type"
     (lateFunction (.mk longT [] false false)),
   reject "reference to a prototype of an incompatible parameter type"
     (lateFunction (.mk intT [longT] false true)),
   reject "reference to an unprototyped type where the parameter is not self-promoting"
     (prog #[fn "f" (.mk intT [charT] false true),
             fn "h" (.mk (ptr (ty (.function (.mk intT [] false false)))) [] false true) #[] #[]
               (some (.block #[] #[.ret (some (e (.conv .functionDecay
                 (lv (.var (.global "f")) (ty (.function (.mk intT [] false false)))) false false [])
                 (ptr (ty (.function (.mk intT [] false false))))))]))]),
   dupSymbol]

/-! ## Complex arithmetic -/

def dT := ty (.float .double)
def dzT := ty (.complex .double)
def fzT := ty (.complex .float)
def one : Nat := 0x3FF0000000000000
def two : Nat := 0x4000000000000000

/-- `double _Complex f(double _Complex z, double x) { body }`, with locals. -/
def cplxFn (body : Array Stmt) (locals : Array LocalVar := #[]) : Program :=
  prog #[fn "f" (.mk dzT [dzT, dT] false true) #[param "z" dzT, param "x" dT] locals
    (some (.block (locals.map (·.name)) body))]
def zR := rd (local_ "z" dzT)
def xR := rd (local_ "x" dT)
def retZ := Stmt.ret (some zR)
def cplxExpr (x : Expr) : Program := cplxFn #[.expr x, retZ]

def complexTests : List TestCase :=
  [pass "double _Complex g = 1.0 + 2.0i;"
     (withGlobals #[gvar "g" dzT (some (gi (.scalar (e (.complexConst (fd one) (fd two)) dzT)) #[.float64 (BitVec.ofNat 64 one), .float64 (BitVec.ofNat 64 two)]))]),
   reject "double _Complex g = 1.0 + 2.0i; with the parts swapped"
     (withGlobals #[gvar "g" dzT (some (gi (.scalar (e (.complexConst (fd one) (fd two)) dzT)) #[.float64 (BitVec.ofNat 64 two), .float64 (BitVec.ofNat 64 one)]))]),
   pass "float _Complex g = 1.0fi;"
     (withGlobals #[gvar "g" fzT (some (gi (.scalar (e (.complexConst (ff 0) (ff 0x3F800000)) fzT)) #[.zeros 4, .float32 0x3F800000]))]),
   -- In a function body, where only `ComplexConstOK` can reject it (the
   -- same statement with binary32 parts passes).
   pass "a float _Complex constant with binary32 parts, as a statement"
     (cplxExpr (e (.complexConst (ff 0) (ff 0x3F800000)) fzT)),
   reject "a float _Complex constant with binary64 parts, as a statement"
     (cplxExpr (e (.complexConst (fd 0) (fd 0x3FF0000000000000)) fzT)),
   reject "a float _Complex constant with one binary64 part, as a statement"
     (cplxExpr (e (.complexConst (ff 0) (fd 0)) fzT)),
   reject "a double constant with a binary32 bit pattern"
     (retNull (e (.conv .cast (e (.floatConst (ff 0)) (ty (.float .double))) true false []) intT)),
   pass "return z * x;" (cplxFn #[.ret (some (e (.arith .mul .complexDouble zR xR false) dzT))]),
   pass "return x / z;" (cplxFn #[.ret (some (e (.arith .div .complexDouble xR zR false) dzT))]),
   reject "complex arithmetic with no complex operand"
     (cplxFn #[.ret (some (e (.arith .mul .complexDouble xR xR false) dzT))]),
   reject "complex arithmetic tagged at the wrong kind"
     (cplxFn #[.ret (some (e (.arith .add .complexFloat zR zR false) dzT))]),
   reject "complex remainder" (cplxFn #[.ret (some (e (.arith .rem .complexDouble zR zR false) dzT))]),
   reject "complex arithmetic at a real kind" (cplxFn #[.ret (some (e (.arith .add .double zR zR false) dzT))]),
   pass "return -z;" (cplxFn #[.ret (some (e (.unary .neg .complexDouble zR) dzT))]),
   reject "return ~z;" (cplxFn #[.ret (some (e (.unary .bitNot .complexDouble zR) dzT))]),
   pass "z == x" (cplxExpr (e (.cmp .eq .complexDouble zR (e (.conv .usualArith xR false false []) dzT) false) intT)),
   reject "z < x" (cplxExpr (e (.cmp .lt .complexDouble zR (e (.conv .usualArith xR false false []) dzT) false) intT)),
   reject "a complex conversion to a real type under the usual arithmetic conversions"
     (cplxExpr (e (.conv .usualArith zR false false []) dT)),
   reject "a double _Complex to float _Complex conversion under the usual arithmetic conversions"
     (cplxExpr (e (.conv .usualArith zR false false []) fzT)),
   pass "(float _Complex)z" (cplxExpr (e (.conv .cast zR false false []) fzT)),
   pass "x = z" (cplxExpr (e (.assign (local_ "x" dT) (e (.conv .assign zR false false []) dT)) dT)),
   pass "(_Bool)z" (cplxExpr (e (.conv .toBool zR false false []) (ty (.int .bool)))),
   pass "if (z)" (cplxFn #[.ite zR .null .null, retZ]),
   pass "__real__ z = 1.0"
     (cplxExpr (e (.assign (lv (.complexPart false (local_ "z" dzT)) dT) (e (.floatConst (fd one)) dT)) dT)),
   reject "__imag__ of a real operand" (cplxExpr (e (.complexPart true xR) dT)),
   reject "__imag__ z as an rvalue of an lvalue operand"
     (cplxExpr (e (.complexPart true (local_ "z" dzT)) dT)),
   reject "__imag__ z without z's qualifiers"
     (cplxFn #[.expr (e (.conv .lvalue (lv (.complexPart true (local_ "c" (.mk (.complex .double) { const := true } none))) dT) false false []) dT), retZ]
       #[var "c" (.mk (.complex .double) { const := true } none)]),
   pass "x *= z"
     (cplxExpr (e (.compoundAssign .mul .complexDouble (local_ "x" dT) zR dT .usualArith .assign false) dT)),
   pass "z += x"
     (cplxExpr (e (.compoundAssign .add .complexDouble (local_ "z" dzT) xR dzT .usualArith .assign false) dzT)),
   reject "x *= x at a complex kind"
     (cplxExpr (e (.compoundAssign .mul .complexDouble (local_ "x" dT) xR dT .usualArith .assign false) dT)),
   reject "x *= z computed in the complex type"
     (cplxExpr (e (.compoundAssign .mul .complexDouble (local_ "x" dT) zR dzT .usualArith .assign false) dT)),
   reject "z++" (cplxExpr (e (.incDec false true (local_ "z" dzT) .complexDouble dzT false) dzT)),
   reject "x * z with x converted implicitly to double _Complex"
     (cplxFn #[.ret (some (e (.arith .mul .complexDouble (e (.conv .usualArith xR false false []) dzT) zR false) dzT))]),
   pass "(double _Complex)x * z"
     (cplxFn #[.ret (some (e (.arith .mul .complexDouble (e (.conv .cast xR false false []) dzT) zR false) dzT))]),
   reject "z *= x with x converted implicitly to double _Complex"
     (cplxExpr (e (.compoundAssign .mul .complexDouble (local_ "z" dzT) (e (.conv .usualArith xR false false []) dzT)
       dzT .usualArith .assign false) dzT)),
   pass "x += w (w float _Complex), computed in double _Complex"
     (cplxFn #[.expr (e (.compoundAssign .add .complexDouble (local_ "x" dT)
       (e (.conv .usualArith (rd (local_ "w" fzT)) false false []) dzT) dT .usualArith .assign false) dT), retZ]
       #[var "w" fzT]),
   reject "x += w computed in float _Complex, x narrowed by a cast"
     (cplxFn #[.expr (e (.compoundAssign .add .complexFloat (local_ "x" dT) (rd (local_ "w" fzT))
       (ty (.float .float)) .cast .assign false) dT), retZ] #[var "w" fzT]),
   reject "x += w computed in float _Complex, x narrowed by the usual conversions"
     (cplxFn #[.expr (e (.compoundAssign .add .complexFloat (local_ "x" dT) (rd (local_ "w" fzT))
       (ty (.float .float)) .usualArith .assign false) dT), retZ] #[var "w" fzT]),
   reject "x *= z converted back by a cast"
     (cplxExpr (e (.compoundAssign .mul .complexDouble (local_ "x" dT) zR dT .usualArith .cast false) dT)),
   pass "__builtin_complex(x, x)" (cplxFn #[.ret (some (e (.builtin .complex #[xR, xR] "__builtin_complex" false) dzT))]),
   reject "__builtin_complex(x, 1)" (cplxFn #[.ret (some (e (.builtin .complex #[xR, ic 1] "__builtin_complex" false) dzT))]),
   reject "a long double _Complex value"
     (cplxFn #[.expr (e (.conv .cast zR false false []) (ty (.complex .longDouble))), retZ])]

/-! ## Common symbols (`GlobalVar.common`) -/

def commonG : GlobalVar := { gvar "c" intT none with common := true }

def commonTests : List TestCase :=
  [pass "a common symbol" (withGlobals #[commonG]),
   reject "a common definition with an initialiser"
     (withGlobals #[{ gvar "c" intT (some (gi (.scalar (ic 1)) #[.int 4 1])) with common := true }]),
   reject "a common declaration" (withGlobals #[{ commonG with status := .declaration }]),
   reject "a common object of internal linkage" (withGlobals #[{ commonG with linkage := .internal }]),
   reject "a thread-local common symbol" (withGlobals #[{ commonG with threadLocal := true }]),
   reject "a weak common symbol" (withGlobals #[{ commonG with attrs := { weak := true } }]),
   reject "a common symbol in a section"
     (withGlobals #[{ commonG with attrs := { sectionName := some ".data.c" } }]),
   pass "a nocommon tentative definition" (withGlobals #[{ commonG with common := false, nocommon := true }]),
   reject "a common symbol marked nocommon" (withGlobals #[{ commonG with nocommon := true }]),
   reject "a nocommon definition with an initialiser"
     (withGlobals #[{ gvar "c" intT (some (gi (.scalar (ic 1)) #[.int 4 1])) with nocommon := true }]),
   reject "a nocommon object of internal linkage"
     (withGlobals #[{ commonG with common := false, nocommon := true, linkage := .internal }]),
   reject "a thread-local nocommon object"
     (withGlobals #[{ commonG with common := false, nocommon := true, threadLocal := true }]),
   reject "a weak nocommon object"
     (withGlobals #[{ commonG with common := false, nocommon := true, attrs := { weak := true } }])]

/-! ## Transparent unions -/

/-- `union { int *p; void *v; }`, transparent when `tr`, with the given
members. -/
def tuU (tr : Bool := true) (isUnion : Bool := true)
    (members : Array Member := #[{ name := some "p", type := ptr intT, offset := 0, align := 8 },
                                 { name := some "v", type := ptr voidT, offset := 0, align := 8 }])
    (size : Nat := 8) : Composite :=
  { tag := none, isUnion, size, align := 8, complete := true, hasFlexibleArray := false,
    packed := false, transparentUnion := tr, members }
def tuT : QualType := ty (.composite 0)
def gT : FunType := .mk voidT [tuT] false true
def gFn : Expr :=
  e (.conv .functionDecay (lv (.var (.global "g")) (ty (.function gT))) false false []) (ptr (ty (.function gT)))
/-- `void g(U); void f(T *x) { g(x); }`, the argument `x` converted into the
union (`toTransparentUnion`). -/
def tuCall (c : Composite) (argT : QualType := ptr intT) (k : ConvKind := .toTransparentUnion)
    (fc : Bool := false) : Program :=
  prog #[fn "g" gT,
         fn "f" (.mk voidT [argT] false true) #[param "x" argT] #[]
           (some (.block #[] #[.expr (e (.call gFn #[e (.conv k (rd (local_ "x" argT)) fc false []) tuT] gT false) voidT),
             .ret none]))]
    #[] #[c]
/-- `f` with the body `stmts`, its parameter `x : int *`, and `g` of type `gt`. -/
def tuBody (gt : FunType) (ret : QualType) (stmts : Array Stmt) (c : Composite := tuU) : Program :=
  prog #[fn "g" gt,
         fn "f" (.mk ret [ptr intT] false true) #[param "x" (ptr intT)] #[] (some (.block #[] stmts))]
    #[] #[c]
/-- `x` converted into the union. -/
def tuX : Expr := e (.conv .toTransparentUnion (rd (local_ "x" (ptr intT))) false false []) tuT
def gFnOf (gt : FunType) : Expr :=
  e (.conv .functionDecay (lv (.var (.global "g")) (ty (.function gt))) false false []) (ptr (ty (.function gt)))
/-- A union `{ long n; ... }` whose later member is `m`. -/
def tuLong (m : Member) : Composite :=
  tuU true true #[{ name := some "n", type := longT, offset := 0, align := 8 }, m]
def ucharT : QualType := ty (.int .uchar)
def bf8 : Member :=
  { name := some "x", type := uintT, offset := 0, align := 4,
    bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 8, signed := false } }
def atomicIntT : QualType := ty (.atomic (.int .int) 4 4)

def transparentTests : List TestCase :=
  [pass "g(x) for a transparent union with an int * member" (tuCall (tuU)),
   pass "g(x) for its void * member" (tuCall (tuU) (ptr voidT)),
   reject "g(x) for a union that is not transparent" (tuCall (tuU false)),
   reject "g(x) of a type that is no member's" (tuCall (tuU) (ptr longT)),
   reject "toTransparentUnion from a cast" (tuCall (tuU) (ptr intT) .toTransparentUnion true),
   reject "a pointer cast to the union" (tuCall (tuU) (ptr intT) .cast),
   reject "toTransparentUnion in a return"
     (tuBody gT tuT #[.ret (some tuX)]),
   reject "toTransparentUnion as an expression statement"
     (tuBody gT voidT #[.expr tuX, .ret none]),
   reject "toTransparentUnion as a variadic argument"
     (let gt : FunType := .mk voidT [intT] true true
      tuBody gt voidT #[.expr (e (.call (gFnOf gt) #[ic 1, tuX] gt false) voidT), .ret none]),
   reject "toTransparentUnion as an argument of an unprototyped callee"
     (let gt : FunType := .mk voidT [] false false
      tuBody gt voidT #[.expr (e (.call (gFnOf gt) #[tuX] gt false) voidT), .ret none]),
   pass "toTransparentUnion for an _Atomic(U) parameter"
     (let gt : FunType := .mk voidT [ty (.atomic (.composite 0) 8 8)] false true
      tuBody gt voidT #[.expr (e (.call (gFnOf gt) #[tuX] gt false) voidT), .ret none]),
   pass "an unsigned char for a bit-field member of width 8" (tuCall (tuLong bf8) ucharT),
   reject "an unsigned int for a bit-field member of width 8" (tuCall (tuLong bf8) uintT),
   pass "an int for an _Atomic(int) member"
     (tuCall (tuLong { name := some "a", type := atomicIntT, offset := 0, align := 4 }) intT),
   pass "a transparent union with a pointer member after the first"
     (prog #[] #[] #[tuLong { name := some "p", type := ptr intT, offset := 0, align := 8 }]),
   reject "a transparent union with a member of array type"
     (prog #[] #[] #[tuLong { name := some "a", type := ty (.array charT (.fixed 8)), offset := 0, align := 1 }]),
   reject "a transparent structure" (tuCall (tuU true false)),
   reject "a transparent union with no members" (prog #[] #[] #[tuU true true #[]]),
   reject "a transparent union whose first member is smaller"
     (prog #[] #[] #[tuU true true #[{ name := some "c", type := charT, offset := 0, align := 1 },
                                     { name := some "p", type := ptr intT, offset := 0, align := 8 }]]),
   reject "a transparent union whose first member is a double"
     (prog #[] #[] #[tuU true true #[{ name := some "d", type := ty (.float .double), offset := 0, align := 8 }]]),
   pass "a transparent union whose first member is a long"
     (prog #[] #[] #[tuU true true #[{ name := some "l", type := longT, offset := 0, align := 8 },
                                     { name := some "i", type := intT, offset := 0, align := 4 }]])]

/-! ## Discarded values, `return` and builtin result types (#138) -/

def dCVoidT : QualType := .mk .void { const := true } none
def dUlongT := ty (.int .ulong)
def dDoubleT := ty (.float .double)
def dFloatT := ty (.float .float)
def dParams : Array Param :=
  #[param "x" intT, param "y" dUlongT, param "d" (ptr voidT), param "s" (ptr dCVoidT),
    param "u" uintT, param "dx" dDoubleT, param "fy" dFloatT]
/-- `R h(int x, unsigned long y, void *d, const void *s, unsigned u, double dx,
float fy) { body }`. -/
def dFn (ret : QualType) (body : Array Stmt) : Program :=
  prog #[fn "h" (.mk ret (dParams.toList.map (·.var.type)) false true) dParams #[] (some (.block #[] body))]
def dX := local_ "x" intT
def dVoid (body : Array Stmt) : Program := dFn voidT (body.push (.ret none))
def dCompound (toC fromC : ConvKind) : Program :=
  dVoid #[.expr (e (.compoundAssign .add (.signed 32) dX (ic 1) intT toC fromC false) intT)]
/-- `x |= u` computed in `unsigned int`, `x` converted to it as if by
assignment: the update `new |= val` of the compare-exchange loop that
`__atomic_fetch_or(&ps->i, u, o)` on a packed (not lock-free) `int` member
lowers to (docs/AST.md, *Atomic operations*). -/
def dFetch (op : ArithOp := .bitOr) (toC : ConvKind := .assign) : Program :=
  dVoid #[.expr (e (.compoundAssign op (.unsigned 32) dX (rd (local_ "u" uintT)) uintT toC .assign false) intT)]
/-- `dx *= fy`, computed in `float` with `dx` converted to it as if by
assignment (C requires `double` arithmetic, 6.5.16.2p3, 6.3.1.8). -/
def dFloatMul : Program :=
  dVoid #[.expr (e (.compoundAssign .mul .float (local_ "dx" dDoubleT) (rd (local_ "fy" dFloatT)) dFloatT
    .assign .assign false) dDoubleT)]
def dBswap (resT : QualType) : Program :=
  dVoid #[.expr (e (.builtin (.bswap 64) #[rd (local_ "y" dUlongT)] "__builtin_bswap64" false) resT)]
def dSize (c : Expr := ic 16) : Expr := e (.conv .assign c false false []) dUlongT
def dMemcpy (resT : QualType) (dst : Expr := rd (local_ "d" (ptr voidT))) (n : Expr := dSize) : Program :=
  dVoid #[.expr (e (.builtin .memcpy #[dst, rd (local_ "s" (ptr dCVoidT)), n] "__builtin_memcpy" false) resT)]

/-- `__builtin_alloca_with_align_and_max(y, 64, max)`, discarded (#365). -/
def dAlloca (max : Nat) (align : Option Nat := some 64) : Program :=
  dVoid #[.expr (e (.builtin (.alloca align (some max)) #[rd (local_ "y" dUlongT)]
    "__builtin_alloca_with_align_and_max" false) (ptr voidT))]

def discardTests : List TestCase :=
  [pass "x; with its lvalue conversion" (dVoid #[.expr (rd dX)]),
   reject "x; as a bare lvalue" (dVoid #[.expr dX]),
   pass "(x, 1)" (dVoid #[.expr (e (.comma (rd dX) (ic 1)) intT)]),
   reject "(x, 1) with a bare lvalue on the left" (dVoid #[.expr (e (.comma dX (ic 1)) intT)]),
   pass "x += 1" (dCompound .usualArith .assign),
   reject "x += 1 converted to the computation type by a cast" (dCompound .cast .assign),
   reject "x += 1 converted back by a cast" (dCompound .usualArith .cast),
   reject "x += 1 converted back by the usual arithmetic conversions" (dCompound .usualArith .usualArith),
   reject "x += 1 converted to int as if by assignment" (dCompound .assign .assign),
   pass "x |= u as a lowered __atomic_fetch_or computes it, in unsigned int" (dFetch),
   pass "x += u as a lowered __atomic_fetch_add computes it, in unsigned int" (dFetch .add),
   pass "x |= u by the usual arithmetic conversions" (dFetch .bitOr .usualArith),
   reject "u <<= u with u converted to unsigned int as if by assignment"
     (dVoid #[.expr (e (.compoundAssign .shl (.unsigned 32) (local_ "u" uintT) (rd (local_ "u" uintT)) uintT
       .assign .assign false) uintT)]),
   pass "u <<= u by the integer promotion"
     (dVoid #[.expr (e (.compoundAssign .shl (.unsigned 32) (local_ "u" uintT) (rd (local_ "u" uintT)) uintT
       .intPromotion .assign false) uintT)]),
   reject "double dx; float fy; dx *= fy computed in float" dFloatMul,
   pass "__builtin_bswap64(y) of type unsigned long" (dBswap dUlongT),
   reject "__builtin_bswap64(y) of type unsigned long long" (dBswap (ty (.int .ullong))),
   pass "return; in a void function" (dVoid #[]),
   reject "return (void)0; in a void function"
     (dFn voidT #[.ret (some (e (.conv .toVoid (ic 0) false false []) voidT))]),
   pass "__builtin_memcpy(d, s, 16)" (dMemcpy (ptr voidT)),
   reject "__builtin_memcpy(d, s, 16) of type void * const"
     (dMemcpy (.mk (.pointer voidT) { const := true } none)),
   reject "__builtin_memcpy(d, s, 16) of type const void *, d converted to it"
     (dMemcpy (ptr dCVoidT) (e (.conv .pointerToPointer (rd (local_ "d" (ptr voidT))) false false []) (ptr dCVoidT))),
   pass "__builtin_memcpy with a folded __int128 constant size"
     (dMemcpy (ptr voidT) (n := dSize (ic 16 (ty (.int .int128))))),
   pass "__builtin_memcpy with a folded constant of a 3-bit field's type"
     (dMemcpy (ptr voidT) (n := dSize (ic 5 (ty (.int (.bits false 3)))))),
   reject "__builtin_memcpy with a nullptr constant size"
     (dMemcpy (ptr voidT) (n := dSize (ic 0 (ty .nullptr)))),
   reject "__builtin_memcpy with a const int constant size"
     (dMemcpy (ptr voidT) (n := dSize (ic 16 (.mk (.int .int) { const := true } none)))),
   pass "__builtin_alloca_with_align_and_max with the largest size_t maximum" (dAlloca (2 ^ 64 - 1)),
   reject "__builtin_alloca_with_align_and_max with a maximum beyond size_t" (dAlloca (2 ^ 64)),
   reject "an alloca node with a maximum and no alignment" (dAlloca 8 none)]

/-! ## The `buffer` forms of the atomic nodes (#154) -/

/-- `void f(int x) { int y, z; ... }`, with `stmt` on `y`, `z` and `x`. -/
def atomicBody (s : Stmt) : Program :=
  prog #[fn "f" (.mk voidT [intT] false true) #[param "x" intT] #[var "y" intT, var "z" intT]
    (some (.block #["y", "z"] #[s, .ret none]))]
def yL := local_ "y" intT
def xL := local_ "x" intT
def zL := local_ "z" intT
/-- `(void)(z = node)`, the copy of a buffer form's result to its buffer. -/
def toZ (node : ExprNode) : Stmt :=
  .expr (e (.conv .toVoid (e (.assign zL (e node intT)) intT) false false []) voidT)

/-- `void f(int x) { int y; register int r asm("r12"); stmt }`. -/
def regBody (s : Stmt) : Program :=
  prog #[fn "f" (.mk voidT [intT] false true) #[param "x" intT]
    #[var "y" intT, { var "r" intT with asmRegister := some "r12" }]
    (some (.block #["y", "r"] #[s, .ret none]))]
def rL := local_ "r" intT

def regBufferTests : List TestCase :=
  [pass "an explicit register variable's value stored atomically"
     (regBody (.expr (e (.atomicStore yL (rd rL) .seqCst false) voidT))),
   reject "an explicit register variable as the buffer of a buffer store"
     (regBody (.expr (e (.atomicStore yL (rd rL) .seqCst true) voidT))),
   reject "an explicit register variable as an atomic object"
     (regBody (.expr (e (.atomicStore rL (ic 1) .seqCst false) voidT))),
   reject "an explicit register variable as the expected object of a compare-exchange"
     (regBody (.expr (e (.atomicCompareExchange yL rL (ic 1) false .seqCst .seqCst false false) (ty (.int .bool)))))]

/-- `void f(double x) { double y; cas(y, x, 0.5); }`, with `writeBack` `wb`. -/
def doubleCas (wb : Bool) : Program :=
  let dT := ty (.float .double)
  prog #[fn "f" (.mk voidT [dT] false true) #[param "x" dT] #[var "y" dT]
    (some (.block #["y"] #[.expr (e (.atomicCompareExchange (local_ "y" dT) (local_ "x" dT)
      (e (.floatConst (fd 0x3FE0000000000000)) dT) false .seqCst .seqCst false wb) (ty (.int .bool))),
      .ret none]))]

def bufferTests : List TestCase :=
  [pass "a buffer store of a buffer's lvalue conversion"
     (atomicBody (.expr (e (.atomicStore yL (rd xL) .seqCst true) voidT))),
   pass "a store that is not a buffer form, of a constant"
     (atomicBody (.expr (e (.atomicStore yL (ic 1) .seqCst false) voidT))),
   reject "a buffer store of a constant"
     (atomicBody (.expr (e (.atomicStore yL (ic 1) .seqCst true) voidT))),
   pass "a buffer exchange of a buffer's lvalue conversion, copied to a buffer"
     (atomicBody (toZ (.atomicExchange yL (rd xL) .seqCst true))),
   reject "a buffer exchange of a constant"
     (atomicBody (toZ (.atomicExchange yL (ic 1) .seqCst true))),
   reject "a buffer exchange whose result is not copied to a buffer"
     (atomicBody (.expr (e (.atomicExchange yL (rd xL) .seqCst true) intT))),
   pass "an exchange that is not a buffer form, its result used"
     (atomicBody (.expr (e (.arith .add (.signed 32) (e (.atomicExchange yL (rd xL) .seqCst false) intT) (ic 1) false) intT))),
   pass "a buffer load copied to a buffer"
     (atomicBody (toZ (.atomicLoad yL .seqCst true))),
   reject "a buffer load whose result is added to (must be copied to a buffer)"
     (atomicBody (.expr (e (.arith .add (.signed 32) (e (.atomicLoad yL .seqCst true) intT) (ic 1) false) intT))),
   pass "a load that is not a buffer form, its result added to"
     (atomicBody (.expr (e (.arith .add (.signed 32) (e (.atomicLoad yL .seqCst false) intT) (ic 1) false) intT))),
   reject "a valued buffer store"
     (atomicBody (.expr (e (.atomicStore yL (rd xL) .seqCst true) intT))),
   pass "a buffer compare-exchange of a buffer's lvalue conversion"
     (atomicBody (.expr (e (.atomicCompareExchange yL xL (rd xL) false .seqCst .seqCst true false)
       (ty (.int .bool))))),
   reject "a buffer compare-exchange of a constant"
     (atomicBody (.expr (e (.atomicCompareExchange yL xL (ic 1) false .seqCst .seqCst true false)
       (ty (.int .bool))))),
   pass "a write-back compare-exchange on an int object (#163)"
     (atomicBody (.expr (e (.atomicCompareExchange yL xL (ic 1) false .seqCst .seqCst false true)
       (ty (.int .bool))))),
   reject "a write-back compare-exchange with relaxed orders (only seq_cst)"
     (atomicBody (.expr (e (.atomicCompareExchange yL xL (ic 1) false .relaxed .relaxed false true)
       (ty (.int .bool))))),
   reject "a write-back compare-exchange with acq_rel and acquire orders"
     (atomicBody (.expr (e (.atomicCompareExchange yL xL (ic 1) false .acqRel .acquire false true)
       (ty (.int .bool))))),
   reject "a write-back buffer compare-exchange"
     (atomicBody (.expr (e (.atomicCompareExchange yL xL (rd xL) false .seqCst .seqCst true true)
       (ty (.int .bool))))),
   pass "a compare-exchange on a double object" (doubleCas false),
   reject "a write-back compare-exchange on a double object (only integers and pointers)" (doubleCas true)]

/-! ## Atomic parameters and unprototyped function types (#159) -/

/-- `void f(void) { (void)g; }`, with `g` declared `int g(a)` but
designated with the compatible type `int ()` (as after a later
declaration `int g();`). -/
def unprotoConv (a : QualType) : Program :=
  let gt : FunType := .mk intT [a] false true
  let knr : FunType := .mk intT [] false false
  let g := e (.conv .functionDecay (lv (.var (.global "g")) (ty (.function knr))) false false [])
    (ptr (ty (.function knr)))
  prog #[fn "g" gt, fn "f" (.mk voidT [] false true) #[] #[]
    (some (.block #[] #[.expr (e (.conv .toVoid g false false []) voidT), .ret none]))]

def selfPromotingTests : List TestCase :=
  [pass "int (_Atomic int) is compatible with int ()" (unprotoConv (ty (.atomic (.int .int) 4 4))),
   reject "int (_Atomic short) is not compatible with int ()"
     (unprotoConv (ty (.atomic (.int .short) 2 2))),
   reject "int (_Atomic float) is not compatible with int ()"
     (unprotoConv (ty (.atomic (.float .float) 4 4)))]

def suites : List (String × List TestCase) :=
  [("checker: atomic self-promotion", selfPromotingTests), ("checker: atomic buffer forms", bufferTests), ("checker: atomic register variables", regBufferTests), ("checker: common symbols", commonTests), ("checker: int f(int x)", addOneTests), ("checker: static initialisers", initTests),
   ("checker: bit-fields", bitTests),
   ("checker: bit-field promotion", bitPromotionTests), ("checker: calls", callTests),
   ("checker: jumps", jumpTests), ("checker: statement expressions", seTests),
   ("checker: forms from real code", realCodeTests), ("checker: floating casts", floatCastTests),
   ("checker: nullptr comparisons", nullptrCmpTests), ("checker: pointer subtraction", ptrDiffTests),
   ("checker: typedefs", typedefTests),
   ("checker: unevaluated operands", unevaluatedTests), ("checker: scale", scaleTests),
   ("checker: nested composites", compositeScaleTests), ("checker: complex arithmetic", complexTests),
   ("checker: transparent unions", transparentTests),
   ("checker: discarded values, returns and builtin types", discardTests)]

end LeanCFrontendTests.CheckTests
