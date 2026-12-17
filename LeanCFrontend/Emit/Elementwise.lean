/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program

/-!
# The helpers `--emit=c` prints for Clang's elementwise builtins

GCC has no `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}`
(`Ast.Builtin.elementwise`), so `--emit=c` prints each node as a call of a
helper function of a reserved name (`helperName`:
`__lean_cfront_elementwise_minimum_double` and the others), whose
definition (`helperText`) it prints too, before the program's declarations
(`docs/AST.md`, *`--emit=c`*). The definition is `extern inline` with
`gnu_inline` and `always_inline`: an inline definition only, which GCC
inlines at every call even at `-O0` and never outputs, so it defines no
symbol, and of external linkage, so that an inline definition with
external linkage may call it too (C11 6.7.4p3 forbids those a reference
to an identifier with internal linkage, as a `static` helper would be). A helper computes the IEEE 754-2019
operation with C's own operations, which GCC compiles as Annex F says: a
NaN operand is tested with `!=` (which raises invalid only for a
signalling NaN) and propagated by `+` (the first NaN operand, quietened,
as `lean-hardware-float`'s x86-64 and AArch64 policies give it; invalid
for a signalling one), equal operands are told apart by the sign bit (so
`−0 < +0`), and the others are compared with `<` or `>`.

Elaborating the output gives the helpers as ordinary functions and the
nodes as calls of them. Printing that program again leaves the helpers'
definitions out and prints the same text for the helpers it calls, so the
output is a fixed point; and the normalisation of the round trip
(`Emit.Normal`) omits their definitions and lists their calls as the
builtins.
-/

namespace LeanCFrontend.Emit.Elementwise

open LeanCFrontend.Ast

/-- The helper of the builtin `op` on operands of type `k` (`float` or
`double`). -/
def helperName (op : MinMaxOp) (k : FloatKind) : String :=
  s!"__lean_cfront_elementwise_{op.suffix}_{if k == .float then "float" else "double"}"

/-- The prefix of every helper's name. -/
def helperPrefix : String := "__lean_cfront_elementwise_"

/-- The helpers, in the order `--emit=c` prints them. -/
def helpers : List (MinMaxOp × FloatKind) :=
  MinMaxOp.all.flatMap fun op => [(op, .float), (op, .double)]

/-- The helper a name names. -/
def helperOf? (name : String) : Option (MinMaxOp × FloatKind) :=
  if !name.startsWith helperPrefix then none else
  helpers.find? fun (op, k) => helperName op k == name

/-- The type of the helper on `k`: `T (T, T)`. -/
def helperType (k : FloatKind) : FunType :=
  .mk (.ofType (.float k)) [.ofType (.float k), .ofType (.float k)] false true

/-- Whether a function of the program is the definition of a helper, as
elaborating `--emit=c` output gives it: of a helper's name and type, with
external linkage, an `always_inline` inline definition only, and defined. -/
def isHelper (f : FunctionDecl) : Bool :=
  f.linkage == .external && f.definition == .inlineOnly && f.alwaysInline &&
    f.body.isSome && f.name == f.symbol &&
    match helperOf? f.name with
    | some (_, k) => f.type == helperType k
    | none => false

/-- The call of the helper of `op` on `k` with the operands `args`, as
elaborating its printed form gives it: a direct call, by a prototype whose
parameters have the operands' type, so they are not converted. -/
def helperCall (op : MinMaxOp) (k : FloatKind) (args : Array Expr) (loc : SrcPos) : Expr :=
  let ft := helperType k
  let fnTy : QualType := .ofType (.function ft)
  let fn : Expr := .mk (.var (.global (helperName op k) none)) fnTy .lvalue loc
  let ptr : Expr := .mk (.conv .functionDecay fn false false) (.ofType (.pointer fnTy)) .rvalue loc
  .mk (.call ptr args ft) (.ofType (.float k)) .rvalue loc

/-- The helper that the callee `fn` of a call names directly, if it names
one. -/
def calledHelper? (fn : Expr) : Option (MinMaxOp × FloatKind) :=
  match fn.node with
  | .conv .functionDecay (.mk (.var (.global s none)) _ _ _) _ _ => helperOf? s
  | _ => none

/-- The definition of the helper of `op` on `k`, one line per element. -/
def helperText (op : MinMaxOp) (k : FloatKind) : Array String :=
  let (t, u, sh) : String × String × Nat :=
    if k == .float then ("float", "unsigned int", 31) else ("double", "unsigned long long", 63)
  let isMax := op matches .maximum | .maximumNumber
  let nan : Array String := match op with
    | .minimum | .maximum => #["  if (__a != __a || __b != __b) return __a + __b;"]
    | .minimumNumber | .maximumNumber =>
      #["  if (__a != __a) return __b != __b ? __a + __b : __b;",
        "  if (__b != __b) return __a;"]
  #[s!"/* {op.builtinName} on {t}: IEEE 754-2019 {match op with
      | .minimum => "minimum" | .maximum => "maximum"
      | .minimumNumber => "minimumNumber" | .maximumNumber => "maximumNumber"} */",
    s!"extern __inline__ __attribute__((__gnu_inline__, __always_inline__)) {t} {helperName op k}({t} __a, {t} __b) \{",
    s!"  {u} __s;"] ++ nan ++
  #["  if (__a == __b) {",
    "    __builtin_memcpy(&__s, &__a, sizeof __s);",
    s!"    return (__s >> {sh}) ? {if isMax then "__b : __a" else "__a : __b"};",
    "  }",
    s!"  return __a {if isMax then ">" else "<"} __b ? __a : __b;",
    "}"]

end LeanCFrontend.Emit.Elementwise
