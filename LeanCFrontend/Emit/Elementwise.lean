/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Link

/-!
# The helpers `--emit=c` prints for Clang's elementwise builtins

GCC has no `__builtin_elementwise_{minimum,maximum,minimumnum,maximumnum}`
(`Ast.Builtin.elementwise`), so `--emit=c` prints each node as a call of a
helper function of a reserved name (`helperName`:
`__lean_cfront_elementwise_minimum_double` and the others), whose
definition (`helperText`) it prints too, before the program's declarations
(`docs/AST.md`, *`--emit=c`*). A node with the `fenvAccess` flag calls the
helper's `_fenv` variant, whose body is in the scope of `#pragma STDC
FENV_ACCESS ON` (and, for GCC, which ignores the pragma, compiled without
optimisation and with `-frounding-math`, as the output's other definitions
with the flag are); the call itself is printed as any operation with the
flag is, stored to a `volatile` object when its value is discarded. The
definition is `extern inline` with `gnu_inline` and `always_inline`: an
inline definition only, which GCC inlines at every call even at `-O0` and
never outputs, so it defines no symbol, and of external linkage, so that
an inline definition with external linkage may call it too (C11 6.7.4p3
forbids those a reference to an identifier with internal linkage, as a
`static` helper would be). A helper computes the IEEE 754-2019 operation
with C's own operations, which GCC compiles as Annex F says: a NaN operand
is tested with `!=` (which raises invalid only for a signalling NaN) and
propagated by `+` (the first NaN operand, quietened, as
`lean-hardware-float`'s x86-64 and AArch64 policies give it; invalid for a
signalling one), equal operands are told apart by the sign bit (so
`−0 < +0`), and the others are compared with `<` or `>`.

Elaborating the output gives the helpers as functions and the nodes as
calls of them. `raise` turns those calls back into the builtins (flagged
for the `_fenv` helpers) and drops the helpers' definitions; `--emit=c`
prints the raised program, so its output is a fixed point, and the
normalisation of the round trip (`Emit.Normal`) lists the raised
program's builtins, flags included.
-/

namespace LeanCFrontend.Emit.Elementwise

open LeanCFrontend.Ast

/-- A helper: the operation, the operands' type (`float` or `double`), and
whether it is the one for nodes with the `fenvAccess` flag, whose body is
in the scope of `#pragma STDC FENV_ACCESS ON`. -/
abbrev Helper := MinMaxOp × FloatKind × Bool

/-- The name of a helper: `__lean_cfront_elementwise_minimum_double`, and
`..._fenv` for the one in the scope of `FENV_ACCESS ON`. -/
def helperName : Helper → String
  | (op, k, fe) =>
    s!"__lean_cfront_elementwise_{op.suffix}_{if k == .float then "float" else "double"}{if fe then "_fenv" else ""}"

/-- The prefix of every helper's name. -/
def helperPrefix : String := "__lean_cfront_elementwise_"

/-- The helpers, in the order `--emit=c` prints them. -/
def helpers : List Helper :=
  MinMaxOp.all.flatMap fun op => [.float, .double].flatMap fun k => [(op, k, false), (op, k, true)]

/-- The helper a name names. -/
def helperOf? (name : String) : Option Helper :=
  if !name.startsWith helperPrefix then none else
  helpers.find? fun h => helperName h == name

/-- The type of the helper on `k`: `T (T, T)`. -/
def helperType (k : FloatKind) : FunType :=
  .mk (.ofType (.float k)) [.ofType (.float k), .ofType (.float k)] false true

/-- The helper a function of the program defines, as elaborating
`--emit=c` output gives it: of a helper's name and type, with external
linkage, an `always_inline` inline definition only, and defined. -/
def helperDef? (f : FunctionDecl) : Option Helper :=
  if f.linkage == .external && f.definition == .inlineOnly && f.alwaysInline &&
      f.body.isSome && f.name == f.symbol then
    match helperOf? f.name with
    | some h => if f.type == helperType h.2.1 then some h else none
    | none => none
  else none

/-- Whether a function of the program is the definition of a helper
(`helperDef?`). -/
def isHelper (f : FunctionDecl) : Bool := (helperDef? f).isSome

/-- The helper that the callee `fn` of a call names directly, if it names
one. -/
def calledHelper? (fn : Expr) : Option Helper :=
  match fn.node with
  | .conv .functionDecay (.mk (.var (.global s none)) _ _ _) _ _ _ => helperOf? s
  | _ => none

/-- The program with the calls of the helpers it defines as the
elementwise builtins they stand for (with the `fenvAccess` flag for the
`_fenv` helpers), and without the helpers' definitions: the program that
`--emit=c` output, elaborated, stands for. `--emit=c` prints the builtins
of this program as calls again, and defines the helpers they call, so its
output is a fixed point; `--emit=decls` lists the builtins. -/
def raise (p : Program) : Program := Id.run do
  let defined : List Helper := (p.functions ++ p.sharedFunctions).toList.filterMap helperDef?
  if defined.isEmpty then return p
  let rw (e : Expr) : Option Expr := match e.node with
    | .call f args _ _ =>
      match calledHelper? f with
      | some h@(op, k, fe) =>
        if defined.contains h && args.size == 2 && e.ty.ty == .float k then
          some (.mk (.builtin (.elementwise op) args op.builtinName fe) e.ty .rvalue e.loc)
        else none
      | none => none
    | _ => none
  let r : Link.Remap := { comp := #[], enum := #[], sym := id, rewrite := some rw }
  let fix (fs : Array FunctionDecl) : Array FunctionDecl :=
    (fs.filter (!isHelper ·)).map fun f => if f.body.isSome then Link.mapFunction r f else f
  return { p with functions := fix p.functions, sharedFunctions := fix p.sharedFunctions }

/-- The definition of a helper, one line per element. The `_fenv` one is
printed as `--emit=c` prints a definition with operations with the flag
(docs/AST.md, *The floating-point environment*): in the scope of
`FENV_ACCESS ON`, and compiled by GCC without optimisation and with
`-frounding-math`. -/
def helperText (gccPragmas : Array String) : Helper → Array String
  | h@(op, k, fe) =>
  let (t, u, sh) : String × String × Nat :=
    if k == .float then ("float", "unsigned int", 31) else ("double", "unsigned long long", 63)
  let isMax := op matches .maximum | .maximumNumber
  let nan : Array String := match op with
    | .minimum | .maximum => #["  if (__a != __a || __b != __b) return __a + __b;"]
    | .minimumNumber | .maximumNumber =>
      #["  if (__a != __a) return __b != __b ? __a + __b : __b;",
        "  if (__b != __b) return __a;"]
  let defn := #[s!"/* {op.builtinName} on {t}: IEEE 754-2019 {match op with
      | .minimum => "minimum" | .maximum => "maximum"
      | .minimumNumber => "minimumNumber" | .maximumNumber => "maximumNumber"}{
        if fe then ", in the scope of FENV_ACCESS ON" else ""} */",
    s!"extern __inline__ __attribute__((__gnu_inline__, __always_inline__)) {t} {helperName h}({t} __a, {t} __b) \{",
    s!"  {u} __s;"] ++ nan ++
  #["  if (__a == __b) {",
    "    __builtin_memcpy(&__s, &__a, sizeof __s);",
    s!"    return (__s >> {sh}) ? {if isMax then "__b : __a" else "__a : __b"};",
    "  }",
    s!"  return __a {if isMax then ">" else "<"} __b ? __a : __b;",
    "}"]
  if !fe then defn else
  #["#pragma " ++ gccPragmas[0]!, "#pragma " ++ gccPragmas[1]!, "#pragma STDC FENV_ACCESS ON"] ++ defn ++
    #["#pragma STDC FENV_ACCESS OFF", "#pragma " ++ gccPragmas[2]!]

end LeanCFrontend.Emit.Elementwise
