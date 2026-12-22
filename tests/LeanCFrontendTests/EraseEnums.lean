/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontendTests.Harness
import LeanCFrontend

/-!
Unit tests for `Program.eraseEnums` (#374; `docs/AST.md`, *Erasing
enumerated types*): every complete enumerated type, at any depth (pointers,
arrays, members, function types, atomics, expressions), becomes its
compatible integer type; an incomplete one stays; enumeration constants
keep their values, and get the compatible type where the frontend gives
them the enumerated type (a C23 fixed underlying type, GNU values outside
`int`). The erased programs pass the checker, keep every object's size and
alignment and their static data, and run as the originals do.
-/

namespace LeanCFrontendTests.EraseEnumTests

open LeanCFrontend LeanCFrontend.Ast

def t := Target.x86_64_linux

def envFor (std : Standard) (gnu : Bool) : Env := { Env.x86_64LinuxGlibc #[] with dialect := ⟨std, gnu⟩ }

def prog (src : String) (std : Standard := .c17) (gnu : Bool := true) : Except String Program :=
  match elaborate (envFor std gnu) src with
  | .ok e => .ok e.program
  | .error ds => .error s!"diagnostics: {ds.toList.map (·.render)}"

/-- The first failure of a list of checks. -/
def all (cs : List (Option String)) : Option String := cs.findSome? id

def expect [BEq α] [Repr α] (what : String) (actual expected : α) : Option String :=
  if actual == expected then none
  else some s!"{what}: expected {repr expected}, got {repr actual}"

def ensure (what : String) (b : Bool) : Option String := if b then none else some what

mutual
/-- Whether `ty` mentions a complete enumerated type of `es` other than one
whose compatible type is `_Bool` (which the erasure keeps). -/
def CType.hasCompleteEnum (es : Array EnumInfo) : CType → Bool
  | .enum id => (es[id]?.map fun e => e.complete && e.compatible != .bool).getD false
  | .pointer q | .array q _ => QualType.hasCompleteEnum es q
  | .function f => FunType.hasCompleteEnum es f
  | .atomic b _ _ => CType.hasCompleteEnum es b
  | _ => false
def QualType.hasCompleteEnum (es : Array EnumInfo) : QualType → Bool
  | .mk ty _ _ => CType.hasCompleteEnum es ty
def FunType.hasCompleteEnum (es : Array EnumInfo) : FunType → Bool
  | .mk r ps _ _ => QualType.hasCompleteEnum es r || QualType.hasCompleteEnumList es ps
def QualType.hasCompleteEnumList (es : Array EnumInfo) : List QualType → Bool
  | [] => false
  | q :: qs => QualType.hasCompleteEnum es q || QualType.hasCompleteEnumList es qs
end

/-- The types an expression node carries besides its own type: the operand
of `sizeof` and `_Alignof`, a call's function type, the computation types
of compound assignments, increments and atomic read-modify-writes. -/
def nodeTypes (x : Expr) : List QualType :=
  match x.node with
  | .sizeofType A _ _ | .alignofType A _ _ | .vlaSizeof A _ => [A]
  | .compoundAssign _ _ _ _ ct _ _ _ | .incDec _ _ _ _ ct _ => [ct]
  | .call _ _ ft _ => [QualType.ofType (.function ft)]
  | .atomicRMW (.arith _ _ ct _ _ _) _ _ _ _ | .atomicRMW (.nand _ ct _ _) _ _ _ _ => [ct]
  | _ => []

/-- The types a statement carries (a `vmStatic` declaration's). -/
def stmtTypes : Stmt → List QualType
  | .vmStatic _ T => [T]
  | _ => []

/-- The expressions of a static initialiser. -/
partial def staticExprs : StaticInit → List Expr
  | .scalar e => [e]
  | .array xs | .struct xs => xs.toList.flatMap staticExprs
  | .union _ x => staticExprs x
  | .string _ | .zero => []

/-- The types of the expressions of the function bodies and of the static
initialisers, the types their nodes carry, and those statements carry. -/
def exprTypes (p : Program) : Array QualType :=
  let ex (a : Array QualType) (x : Expr) : Array QualType :=
    foldE (fun a (x : Expr) => (a.push x.ty).append (nodeTypes x).toArray)
      (fun a s => a.append (stmtTypes s).toArray) a x
  let inBodies := p.functions.foldl (fun acc f => match f.body with
    | some b => foldS (fun a (x : Expr) => (a.push x.ty).append (nodeTypes x).toArray)
        (fun a s => a.append (stmtTypes s).toArray) acc b.body
    | none => acc) #[]
  p.globals.foldl (fun acc g => match g.init with
    | some gi => (staticExprs gi.typed).foldl ex acc
    | none => acc) inBodies

/-- The types `exprTypes` finds that only nodes carry: those of the
operands of `sizeof` and `_Alignof`, calls, compound assignments,
increments and atomic read-modify-writes. -/
def carriedTypes (p : Program) : Array QualType :=
  p.functions.foldl (fun acc f => match f.body with
    | some b => foldS (fun a (x : Expr) => a.append (nodeTypes x).toArray)
        (fun a s => a.append (stmtTypes s).toArray) acc b.body
    | none => acc) #[]

/-- The integer constants of the function bodies, with their types. -/
def intConsts (p : Program) : Array (Int × QualType) :=
  p.functions.foldl (fun acc f => match f.body with
    | some b => foldS (fun a (x : Expr) => match x.node with
        | .intConst v => a.push (v, x.ty)
        | _ => a) (fun a _ => a) acc b.body
    | none => acc) #[]

/-- Every type the program gives (objects, members, functions, parameters,
locals, typedefs, expressions) that mentions a complete enumerated type. -/
def completeEnumTypes (p : Program) : List QualType :=
  let es := p.enums
  let tys := p.globals.toList.map (·.type) ++
    (p.composites.toList.flatMap fun C => C.members.toList.map (·.type)) ++
    (p.functions.toList.map fun f => QualType.ofType (.function f.type)) ++
    (p.functions.toList.flatMap fun f => match f.body with
      | some b => b.params.toList.flatMap (fun pa => [pa.var.type, pa.incoming]) ++
          b.locals.toList.map (·.type)
      | none => []) ++
    p.typedefs.toList.map (·.2) ++ (exprTypes p).toList
  tys.filter (QualType.hasCompleteEnum es)

def obj (p : Program) (n : String) : Option GlobalVar := p.globals.find? (·.name == n)

/-- The common checks on the erasure of a program: no complete enumerated
type left; the checker accepts it; every object keeps its size and
alignment, and the static data (`Elab.staticData`) are the same. -/
def common (p : Program) : Option String :=
  let q := p.eraseEnums
  all [ensure "the original mentions a complete enumerated type"
         !(completeEnumTypes p).isEmpty,
       expect "complete enumerated types left" (completeEnumTypes q).length 0,
       ensure "the checker rejects the erased program" (Check.checkWellTyped t q).isOk,
       ensure "an object's size or alignment changed" <|
         (p.globals.zip q.globals).all fun (g, h) =>
           Check.sizeOfTy t p g.type.ty == Check.sizeOfTy t q h.type.ty &&
           Check.alignOfTy t p g.type.ty == Check.alignOfTy t q h.type.ty,
       ensure "the static data differ" <|
         match Elab.staticData { target := t } p, Elab.staticData { target := t } q with
         | .ok a, .ok b => a == b
         | _, _ => false,
       expect "the enum table" (q.enums.map (·.enumerators)) (p.enums.map (·.enumerators))]

def onProg (name src : String) (test : Program → Option String) (std : Standard := .c17)
    (gnu : Bool := true) (full : Bool := true) : TestCase :=
  { name, run := pure <| match prog src std gnu with
      | .ok p => all [if full then common p else none, test p]
      | .error e => some e }

def nested : TestCase :=
  onProg "nested enumerated types: pointers, arrays, members, functions, atomics"
    ("enum E { A, B = 5 };\n" ++
     "enum E *pe; enum E arr[3] = { A, B, A }; _Atomic enum E ae;\n" ++
     "struct S { enum E m; enum E (*fp)(enum E, enum E *); enum E a[2]; } s = { B, 0, { A, B } };\n" ++
     "typedef enum E T; T td;\n" ++
     "enum E id(enum E x) { enum E y = x; return y; }\n" ++
     "int main(void) { enum E (*f)(enum E) = id; return f(B) + (int)sizeof(enum E) + s.a[1]; }\n")
    fun p =>
      let q := p.eraseEnums
      let k := (p.enums[0]?.map (·.compatible)).getD .int
      all [expect "pe" ((obj q "pe").map (·.type.ty)) (some (.pointer (.mk (.int k) {} none))),
           expect "arr" ((obj q "arr").map (·.type.ty)) (some (.array (.mk (.int k) {} none) (.fixed 3))),
           expect "ae" ((obj q "ae").map (·.type.ty.nonAtomic)) (some (.int k)),
           expect "the constants keep their values and type int"
             (((intConsts q).toList.filter (·.1 == 5)).head?.map (·.2.ty)) (some (CType.int .int))]

def incomplete : TestCase :=
  onProg "an incomplete enumerated type stays"
    "enum H; enum H *ph; enum E { A } e; int main(void) { return ph == 0 && e == A; }"
    fun p =>
      let q := p.eraseEnums
      match ((obj p "ph").map (·.type.ty) : Option CType), ((obj q "ph").map (·.type.ty) : Option CType) with
      | some (.pointer (.mk (.enum id) _ _)), some ty' =>
        all [expect "ph" ty' (.pointer (.mk (.enum id) {} none)),
             ensure "H is incomplete" !((p.enums[id]?.map (·.complete)).getD true)]
      | _, _ => some "ph is not a pointer to an enumerated type"

def fixedUnderlying : TestCase :=
  onProg "a C23 fixed underlying type"
    ("enum F : unsigned char { X = 200, Y };\n" ++
     "enum F f = X; enum F *pf = &f;\n" ++
     "int main(void) { enum F g = Y, h = X; return (g == 201) + (sizeof X == 1) + f; }\n")
    (std := .c23) (gnu := false)
    fun p =>
      let q := p.eraseEnums
      all [expect "f" ((obj q "f").map (·.type.ty)) (some (.int .uchar)),
           expect "pf" ((obj q "pf").map (·.type.ty)) (some (.pointer (.mk (.int .uchar) {} none))),
           expect "the constant X" ((((intConsts q).toList.filter (·.1 == 200)).map (·.2.ty)).eraseDups)
             [.int .uchar]]

def gnuOutsideInt : TestCase :=
  onProg "a GNU enumeration with values outside int"
    ("enum G { SMALL = 1, BIG = 0x100000000 };\n" ++
     "enum G g = BIG;\n" ++
     "int main(void) { enum G h = SMALL, i = BIG; return (int)(i >> 32) + (int)(g >> 32) + (int)h + (int)sizeof BIG; }\n")
    fun p =>
      let q := p.eraseEnums
      let k := (p.enums[0]?.map (·.compatible)).getD .int
      all [ensure "the compatible type is wider than int" (k == .long || k == .ulong),
           expect "g" ((obj q "g").map (·.type.ty)) (some (.int k)),
           expect "the constant BIG" ((((intConsts q).toList.filter (·.1 == 0x100000000)).map (·.2.ty)).eraseDups)
             [.int k]]

/-- A chain of typedefs over an enumerated type, each a pointer to a
function taking and returning the one before (#258's shape, a tree of
about 2^48 nodes): the erasure, the checker on it and its JSON encoding
take time linear in the chain. -/
def chain : TestCase :=
  let n := 48
  let decls := (List.range n).map fun i => s!"typedef T{i} (*T{i+1})(T{i});\n"
  onProg "a typedef chain over an enumerated type is erased once per node"
    ("enum E { A, B }; typedef enum E T0;\n" ++ String.join decls ++
     s!"T{n} f; T{n} g(T{n} x) \{ return x; }\nint main(void) \{ g(f); return 0; }\n")
    -- (Not `common`, whose walks of the types follow the trees.)
    (full := false) fun p =>
      let q := p.eraseEnums
      all [ensure "the checker rejects the erased program" (Check.checkWellTyped t q).isOk,
           ensure "the erased program does not encode" (Ast.JsonCodec.encodeChecked q).toOption.isSome,
           ensure "the erased program runs otherwise"
             ((Interp.run p t {}).render == (Interp.run q t {}).render)]

/-- The erased program runs as the original does. -/
def runs : TestCase :=
  { name := "the erased program runs as the original",
    run := pure <| match prog
      ("enum E { A = -1, B = 7 }; struct S { enum E e : 4; enum E f; };\n" ++
       "struct S s = { B, A };\n" ++
       "int main(void) { enum E x = s.e; switch (x) { case B: return s.f == A ? 3 : 4; default: return 5; } }\n") with
      | .ok p =>
        let r0 := Interp.run p t {}
        let r1 := Interp.run p.eraseEnums t {}
        all [common p, ensure "the reports differ" (r0.render == r1.render),
             expect "the exit status" r0.exitCode 3]
      | .error e => some e }

/-- The types nodes carry are erased: the operands of `sizeof` and
`_Alignof`, a call's function type, the computation types of compound
assignments, increments and atomic read-modify-writes. -/
def carried : TestCase :=
  onProg "the types expression nodes carry"
    ("enum E { A, B = 5 };\n" ++
     "enum E id(enum E x) { return x; }\n" ++
     "_Atomic enum E ae;\n" ++
     "int main(void) {\n" ++
     "  enum E e = A; enum E (*f)(enum E) = id;\n" ++
     "  e += 1; e++; ae += 1; e = f(e);\n" ++
     "  return (int)sizeof(enum E) + (int)_Alignof(enum E *) + (int)sizeof(enum E (*)[2]) + e;\n" ++
     "}\n")
    fun p =>
      let es := p.enums
      let q := p.eraseEnums
      all [ensure "no carried type mentions the enumerated type"
             ((carriedTypes p).any (QualType.hasCompleteEnum es)),
           expect "carried types left" ((carriedTypes q).toList.filter (QualType.hasCompleteEnum es)).length 0]

/-- A C23 enumerated type with underlying type `bool` stays: `_Bool`
converts differently from the other integer types (`e += p`). -/
def boolBacked : TestCase :=
  onProg "an enumerated type with underlying type bool stays"
    ("enum B : bool { NO, YES }; enum B b = YES; enum B *pb = &b;\n" ++
     "enum E { A } e = A;\n" ++
     "int main(void) { enum B c = b; return c + (int)sizeof(enum B) + e; }\n")
    (std := .c23) (gnu := false)
    fun p =>
      let q := p.eraseEnums
      match ((obj p "b").map (·.type.ty) : Option CType) with
      | some (.enum id) =>
        all [ensure "B's compatible type is bool" ((p.enums[id]?.map (·.compatible)) == some .bool),
             expect "b" ((obj q "b").map (·.type.ty)) (some (.enum id)),
             expect "pb" ((obj q "pb").map (·.type.ty)) (some (.pointer (.mk (.enum id) {} none))),
             ensure "e is not erased"
               (match ((obj q "e").map (·.type.ty) : Option CType) with | some (.int _) => true | _ => false)]
      | _ => some "b is not of an enumerated type"

def suites : List (String × List TestCase) :=
  [("erase-enums", [nested, incomplete, fixedUnderlying, gnuOutsideInt, chain, runs, carried,
    boolBacked])]

end LeanCFrontendTests.EraseEnumTests
