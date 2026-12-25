/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program
import LeanCFrontend.Check.WellTyped
import LeanCFrontend.Link.LibraryNames
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Linking translation units

`link` combines the elaborated translation units of one program into one
`Program`, as a static linker combines their objects, so that the
interpreter can run a multi-file program (`lean-cfront --run a.c b.c`,
`docs/INTERP.md`, *Several translation units*). It is a testing aid: the
compiler core links objects itself.

- Every identifier of internal linkage (or none: lifted block-scope statics,
  file-scope compound literals) and every string literal of unit `N`
  (counting from 0) is renamed to `SYMBOL@N`, so that the units' own
  objects stay distinct; a `static` function named `main` is renamed
  `main@N` too, so that the program starts at the external `main`.
- External symbols are shared, objects and functions in one namespace. A
  symbol defined in one unit (by a definition or a tentative definition,
  which is an ordinary definition unless it is a common symbol) and
  declared in others is one entity; its declarations elsewhere are dropped. Two strong
  definitions of the same symbol (two objects, two functions or one of
  each) are an error; otherwise the strong definition prevails, or the
  first weak one. Common symbols (`GlobalVar.common`) are merged as the ELF
  linker merges them: a strong definition prevails over them, and they
  prevail over weak definitions; several of them are one object, the first
  of the largest size, with the largest alignment. A GNU alias denotes the definition of its own unit: a
  weak definition that another unit's overrides is kept, as an internal
  `SYMBOL@N`, when an alias of its unit targets it. An inline definition
  (`inlineOnly`) is dropped when another unit has an external definition,
  so a call uses the external one (C11 6.7.4p7 lets a call use either).
- An external symbol a unit uses (C11 6.9p5, `Program.usedExternals`)
  that the AST no longer refers to (constant folding, or an operand typed
  but not evaluated, dropped the reference) must be defined by some unit,
  unless it is weak or the C library's (declared in system-header
  context, or a name of the standard library, `libraryNames`), or the
  using unit defines it through an assembler name: otherwise the link is an
  error, `undefined reference` (`checkUses`; after the choice of the
  definitions, whose references are the ones that remain). GCC links such
  programs, its output having no reference left; the frontend is stricter on purpose (decision 78). The linked
  program's `usedExternals` are those of every unit.
- The other names of each unit's symbols (`Program.sharedGlobals`,
  `Program.sharedFunctions`) are dropped: a reference through one
  (`VarRef.global s (some n)`) becomes one to the symbol's entry, `*(T
  *)&x` (for a function, through `x` decayed) with `T` the type it was
  made with, which need not be compatible with the entry's.
- The composite and enum tables are merged (`linkTables`). A complete
  structure or union of a later unit is identified with an earlier unit's
  entry when they are the same type (`crossCompat` with `strict`,
  compared with the entry's first definition): the same kind and tag (or
  both untagged), and the same members, of the same types, at the same
  offsets, recursively: a composite contained by value or reached through
  a pointer is compared with its members, unless it is tagged and
  incomplete in both units, when its tag suffices (`crossCompat` assumes a
  pair of composites met again compatible, so that a structure with a
  pointer to itself is compared once; `linkKey` first narrows the
  candidates). A definition compatible with an earlier unit's entry (C11
  6.2.7p1, `crossCompat`) though not the same type is an entry of its own,
  and the two list each other (`Composite.linkedCompatible`, decision
  95a): types compatible but not the same (an array of unknown length and
  one of a constant length, a function type with and one without a
  prototype, an enumerated type and its compatible integer type, a union's
  members in another order, matched by name), the composites that contain
  them or point to them, and a composite reached through a pointer to a
  tag incomplete in one unit only, compared by its tag. One entry has one
  unit's member types, which must be each unit's own (the checker compares
  a member's type with the access), and the units refer to members by
  position, so such definitions are not merged; each unit's objects keep
  their types (issue #577), and the pair is compatible
  (`Program.linkedTagCompat`), as C requires, and not transitively
  (compatibility across units is not: a structure pointing to a tag one
  unit leaves incomplete is compatible with those of two units that
  complete it differently, which are not with each other). Two
  definitions of one unit (untagged, or of prototype scope) are not
  related through other units' entries: an entry is not shared by a unit
  one of whose entries it is related to, nor when another definition of
  the unit is compatible with it, or the definition with another entry of
  one of the entry's units (each is then an entry of its own, compatible
  with the others' of other units). The pairs are then narrowed to
  those whose members, in the linked table, are compatible with the
  table's relation (`pruneLinkedCompatible`, `linkedPairError?`, the check
  of the JSON decoder). Whether a union is transparent
  (GCC's `transparent_union`) does not take part: it changes how arguments
  convert in the units that declare it so, not the type (GCC links such
  units, with `-flto -Werror=lto-type-mismatch` too), and the linked union is
  transparent when any unit's is. Enumerations likewise, by tag,
  type and enumerators (in any order, `enumKey`). A forward declaration (an incomplete tagged
  structure or union, `enum E;` or C23 `enum E : T;`) is bound to the
  definition of its tag, when there is one (for a structure or union, in
  another unit: a unit's own definition of the tag is another type, as one
  of prototype scope is). Otherwise the forward declarations of a tag share
  one incomplete entry, whatever the order of the units. When other units
  define a structure or union tag differently, the entry lists those
  definitions (`Composite.linkedForward`; the forward declarations with
  the same ones share it): it is compatible with each of them (C11
  6.2.7p1: an incomplete type of one unit is compatible with the
  completion of its tag in each other unit, and compatibility across units
  is not transitive), so that each declaration and call of the forward
  declaration's unit is compared, as C requires, with the definitions of
  the unit it reaches, and two definitions that differ stay incompatible
  (`Program.linkedTagCompat`, `Check.Compatible.linkedTag`). When several
  units define an enum tag
  differently, its forward declaration is bound to the one its
  declarations connect it to (an external symbol declared in both units,
  whose types have the forward declaration and the definition at the same
  position). Only entries actually added get a new number; types, members
  and initialisation paths are renumbered accordingly.
-/

namespace LeanCFrontend.Link

open Ast

/-- The renumbering of a unit's types: its composite and enum entries by
their linked numbers, and the layouts of atomic types of composites. -/
structure TypeRemap where
  comp : Array Nat
  enum : Array Nat
  /-- The size and alignment of each complete composite (by its new
  number): those of an atomic type of it formed while it was incomplete,
  which records 0 for both until then (`Elab.makeAtomic`). -/
  atomicLayout : Nat → Option (Nat × Nat) := fun _ => none

/-- The atomic version of the renumbered type `b`, recorded with size `sz`
and alignment `al`: an atomic structure or union formed while it was
incomplete (recorded with 0 for both) gets its layout. -/
def TypeRemap.atomicOf (r : TypeRemap) (b : CType) (sz al : Nat) : CType :=
  match b, sz, al with
  | .composite id, 0, 0 =>
    match r.atomicLayout id with
    | some (s, a) => .atomic b s a
    | none => .atomic b 0 0
  | _, _, _ => .atomic b sz al

mutual
/-- A type of the unit, renumbered (the specification: `TypeRemap.ctM`
computes it once per shared node). -/
def TypeRemap.ct (r : TypeRemap) : CType → CType
  | .pointer q => .pointer (r.qt q)
  | .array e n => .array (r.qt e) n
  | .function f => .function (r.ft f)
  | .composite id => .composite (r.comp[id]?.getD id)
  | .enum id => .enum (r.enum[id]?.getD id)
  | .atomic b sz al => r.atomicOf (r.ct b) sz al
  | t => t
termination_by t => sizeOf t

def TypeRemap.qt (r : TypeRemap) : QualType → QualType
  | .mk t q w => .mk (r.ct t) q w
termination_by q => sizeOf q

-- (`List.map` runs as the tail-recursive `List.mapTR`: a prototype may have
-- very many parameters.)
def TypeRemap.ft (r : TypeRemap) : FunType → FunType
  | .mk ret ps v p => .mk (r.qt ret) (ps.attach.map fun ⟨q, _⟩ => r.qt q) v p
termination_by f => sizeOf f
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_›; omega)
end

theorem TypeRemap.ft_mk (r : TypeRemap) (ret : QualType) (ps : List QualType) (v p : Bool) :
    r.ft (.mk ret ps v p) = .mk (r.qt ret) (ps.map r.qt) v p := by
  rw [TypeRemap.ft]
  congr 1
  induction ps with
  | nil => rfl
  | cons q ps ih => simp

/-- The most parameters of a function type that the link's comparisons
(`crossCM`, `enumPairsCM`) follow directly, without their memo, when its
components are flat (`FunType.isFlatParts`). -/
def linkDirectParams : Nat := 16

/-- Whether the link's comparisons follow a function type directly: its
components are flat (`FunType.isFlatParts`) and it has at most
`linkDirectParams` parameters, which is checked first, in constant time.
Comparing such a type costs less than looking it up in a memo; a flat
prototype of more parameters goes through the memo, as one whose
components are not flat does, so that a type that many members or
parameters share takes time linear in its uses and parameters, not in
their product (issue #639). -/
@[inline] def linkDirect (f : FunType) : Bool :=
  match f with
  | .mk _ ps _ _ => (ps.drop linkDirectParams).isEmpty && f.isFlatParts

/-! ### Renumbering shared types

The elaborator shares the components of types, so a type can be
exponentially larger as a tree than in memory (a chain of typedefs of
function types, each taking and returning the one before, issue #620), and
`TypeRemap.ct`, which follows the tree, builds the whole tree. `ctM`
renumbers each node of a function type once, through a memo of the
renumbered nodes keyed by their address in memory (`RemapMemo`), so that
the renumbered type shares its nodes as the type does. The memo is a
`Squash` of entries that carry their proof, so that what the walk returns
does not depend on the addresses; the compiled code runs `ctM` in place of
`ct` (`mapQT_eq_fast`), from the memo of the unit's declared types
(`Remap.types`, which `link` fills). -/

/-- Renumbered function types, by the address of the node: those of the
unit's declared types (`base`, which `Remap.warm` fills and the walks of
the link only read, so that each walk from it does not copy it), and those
recorded since (`extra`). -/
structure RemapMemo (r : TypeRemap) where
  base : Std.HashMap UInt64 (CType × CType)
  okb : ∀ (k : UInt64) (e : CType × CType), base[k]? = some e → e.2 = r.ct e.1
  extra : Std.HashMap UInt64 (CType × CType)
  oke : ∀ (k : UInt64) (e : CType × CType), extra[k]? = some e → e.2 = r.ct e.1

def RemapMemo.empty (r : TypeRemap) : RemapMemo r :=
  ⟨{}, fun _ _ he => by simp at he, {}, fun _ _ he => by simp at he⟩

instance (r : TypeRemap) : Inhabited (Squash (RemapMemo r)) := ⟨Squash.mk (.empty r)⟩

/-- The entry of `t` in `m` under key `k`: checked to be of `t` by the
pointer-equality shortcut of `ptrSame`, which holds at once (an entry is
recorded under the key of its own address, and the memo keeps its node
alive). -/
def RemapMemo.find {r : TypeRemap} (m : Std.HashMap UInt64 (CType × CType))
    (ok : ∀ (k : UInt64) (e : CType × CType), m[k]? = some e → e.2 = r.ct e.1) (k : UInt64)
    (t : CType) : Option { x : CType // x = r.ct t } :=
  match h : m[k]? with
  | some e => if hs : CType.ptrSame e.1 t then some ⟨e.2, by rw [ok k e h, CType.ptrSame_eq hs]⟩ else none
  | none => none

/-- The renumbering of `t` recorded under key `k`. -/
def RemapMemo.get {r : TypeRemap} (M : RemapMemo r) (k : UInt64) (t : CType) :
    Option { x : CType // x = r.ct t } :=
  (RemapMemo.find M.base M.okb k t).or (RemapMemo.find M.extra M.oke k t)

/-- Record `x`, the renumbering of `t`, under key `k` (in `extra`). -/
def RemapMemo.set {r : TypeRemap} (M : RemapMemo r) (k : UInt64) (t x : CType) (h : x = r.ct t) :
    RemapMemo r :=
  { M with
    extra := M.extra.insert k (t, x)
    oke := fun k' e he => by
      simp only [Std.HashMap.getElem?_insert] at he
      split at he
      next => simp only [Option.some.injEq] at he; rw [← he]; exact h
      next => exact M.oke k' e he }

/-- The memo with what it records since `base` made its `base`, when that
is empty (after `Remap.warm`'s walks, which start from an empty memo). -/
def RemapMemo.freeze {r : TypeRemap} (M : RemapMemo r) : RemapMemo r :=
  if M.base.isEmpty then ⟨M.extra, M.oke, {}, fun _ _ he => by simp at he⟩ else M

/-- What a walk through a `RemapMemo r` returns: the memo, and a result that
is `x`. -/
abbrev RemapRes {α : Type} (r : TypeRemap) (x : α) := { p : Squash (RemapMemo r) × α // p.2 = x }

instance {α : Type} (r : TypeRemap) (x : α) : Subsingleton (RemapRes r x) :=
  ⟨fun ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hc⟩ => by
    simp only at ha hc; subst ha; subst hc; rw [Subsingleton.elim a c]⟩

instance {α : Type} (r : TypeRemap) (x : α) : Inhabited (RemapRes r x) := ⟨⟨(default, x), rfl⟩⟩

mutual
/-- `r.ct t`, through the memo `S` at every function type, the nodes
reached along several paths: so that the renumbered types share their
function types as the unit's do, even those that the link's comparisons
follow directly (`linkDirect`), which `linkedPairError?` (through
`pruneLinkedCompatible`) compares through its memo, by address: a copy of
a function type without a prototype at each member, against a wide
prototype, was checked against each of its parameters at each member
(the Codex review of #639). (Each a `partial def` whose result carries
its proof.) -/
partial def TypeRemap.ctM (r : TypeRemap) (S : Squash (RemapMemo r)) (t : CType) : RemapRes r (r.ct t) :=
  match ht : t with
  | .pointer q =>
    let x := r.qtM S q
    ⟨(x.1.1, .pointer x.1.2), by rw [x.2]; simp only [TypeRemap.ct]⟩
  | .array e n =>
    let x := r.qtM S e
    ⟨(x.1.1, .array x.1.2 n), by rw [x.2]; simp only [TypeRemap.ct]⟩
  | .function f =>
    withPtrAddr t (fun u =>
      let k := PairMemo.key u
      Squash.lift S fun M =>
        match M.get k t with
        | some x => ⟨(S, x.1), by rw [x.2, ht]⟩
        | none =>
          let y := r.ftM S f
          have hv : CType.function y.1.2 = r.ct t := by rw [ht, y.2]; simp only [TypeRemap.ct]
          ⟨(Squash.lift y.1.1 fun M' => Squash.mk (M'.set k t _ hv), .function y.1.2), by
            show CType.function y.1.2 = _; rw [hv, ht]⟩)
      (fun _ _ => Subsingleton.elim _ _)
  | .atomic b sz al =>
    let x := r.ctM S b
    ⟨(x.1.1, r.atomicOf x.1.2 sz al), by rw [x.2]; simp only [TypeRemap.ct]⟩
  | t => ⟨(S, r.ct t), rfl⟩

partial def TypeRemap.qtM (r : TypeRemap) (S : Squash (RemapMemo r)) (q : QualType) : RemapRes r (r.qt q) :=
  match q with
  | .mk t qs w =>
    let x := r.ctM S t
    ⟨(x.1.1, .mk x.1.2 qs w), by rw [x.2]; simp only [TypeRemap.qt]⟩

partial def TypeRemap.ftM (r : TypeRemap) (S : Squash (RemapMemo r)) (f : FunType) : RemapRes r (r.ft f) :=
  match f with
  | .mk ret ps v p =>
    let x := r.qtM S ret
    let l := r.paramsM x.1.1 ps []
    ⟨(l.1.1, .mk x.1.2 l.1.2 v p), by rw [TypeRemap.ft_mk]; show FunType.mk x.1.2 l.1.2 v p = _; rw [x.2, l.2]; simp⟩

/-- The renumbered parameters `ps`, after `acc` reversed (tail recursive: a
prototype may have very many parameters). -/
partial def TypeRemap.paramsM (r : TypeRemap) (S : Squash (RemapMemo r)) :
    (ps acc : List QualType) → RemapRes r (acc.reverse ++ ps.map r.qt)
  | [], acc => ⟨(S, acc.reverse), by simp⟩
  | q :: ps, acc =>
    let x := r.qtM S q
    let y := r.paramsM x.1.1 ps (x.1.2 :: acc)
    ⟨y.1, by rw [y.2, x.2]; simp⟩
end

structure Remap extends TypeRemap where
  sym : String → String
  /-- The unit's entry of each symbol that other names share, by symbol:
  whether it is a function, and its type (before renumbering), for
  `lowerShared`. -/
  owners : Std.HashMap String (Bool × QualType) := {}
  /-- A rewrite of the mapped expressions: what an expression, with its
  operands already mapped, becomes, or none to keep it (printing `--emit=c`
  output again turns the calls of its helpers back into the elementwise
  builtins, `Emit.Elementwise.raise`). -/
  rewrite : Option (Expr → Option Expr) := none
  /-- The renumbered function types of the unit's declarations (`warm`),
  which each renumbering starts from (`mapQT_eq_fast`): so that the types
  of the program share their renumbered nodes as they share their nodes. -/
  types : Squash (RemapMemo toTypeRemap) := default

instance : Inhabited Remap := ⟨{ comp := #[], enum := #[], sym := id }⟩

def mapCT (r : Remap) (t : CType) : CType := r.toTypeRemap.ct t
def mapQT (r : Remap) (q : QualType) : QualType := r.toTypeRemap.qt q
def mapFT (r : Remap) (f : FunType) : FunType := r.toTypeRemap.ft f

/-- `mapCT`, `mapQT` and `mapFT` as the compiled code runs them: through the
memo, from `Remap.types`. -/
def mapCTFast (r : Remap) (t : CType) : CType := (r.toTypeRemap.ctM r.types t).1.2
def mapQTFast (r : Remap) (q : QualType) : QualType := (r.toTypeRemap.qtM r.types q).1.2
def mapFTFast (r : Remap) (f : FunType) : FunType := (r.toTypeRemap.ftM r.types f).1.2

@[csimp] theorem mapCT_eq_fast : @mapCT = @mapCTFast := by
  funext r t; exact (r.toTypeRemap.ctM r.types t).2.symm
@[csimp] theorem mapQT_eq_fast : @mapQT = @mapQTFast := by
  funext r q; exact (r.toTypeRemap.qtM r.types q).2.symm
@[csimp] theorem mapFT_eq_fast : @mapFT = @mapFTFast := by
  funext r f; exact (r.toTypeRemap.ftM r.types f).2.symm

/-- `r` with the renumbered nodes of the types `qs` and of the function
types `fs` recorded (`Remap.types`). -/
def Remap.warm (r : Remap) (qs : Array QualType) (fs : Array FunType) : Remap :=
  let S := qs.foldl (fun S q => (r.toTypeRemap.qtM S q).1.1) r.types
  let S := fs.foldl (fun S f => (r.toTypeRemap.ftM S f).1.1) S
  { r with types := Squash.lift S fun M => Squash.mk M.freeze }

def mapStep (r : Remap) : SubobjectStep → SubobjectStep
  | .member c i => .member (r.comp[c]?.getD c) i
  | s => s

def mapRMW (r : Remap) : AtomicRMWOp → AtomicRMWOp
  | .arith op k ct a b fe => .arith op k (mapQT r ct) a b fe
  | .nand k ct a b => .nand k (mapQT r ct) a b
  | op => op

/-- The reference `*(T *)&x` to the entry `x` of a symbol, of type `own`,
for a reference of type `T` made through another name of the symbol: the
entry's object or code, through the type the reference was made with. A
function designator is decayed rather than having its address taken. -/
def lowerShared (isFunction : Bool) (sym : String) (own T : QualType) (loc : SrcPos) : Expr :=
  let x : Expr := .mk (.var (.global sym)) own .lvalue loc
  let addr : Expr :=
    if isFunction then .mk (.conv .functionDecay x false false []) (.ofType (.pointer own)) .rvalue loc
    else .mk (.addrOf x) (.ofType (.pointer own)) .rvalue loc
  .mk (.deref (.mk (.conv .pointerToPointer addr false false []) (.ofType (.pointer T)) .rvalue loc) false) T .lvalue loc

mutual
def mapE (r : Remap) : Expr → Expr
  -- Through another name of the symbol, which the linked program does not
  -- keep: the entry, through the type the reference was made with.
  -- (`fixAtomics`, within one unit, has no `owners` and keeps the name.)
  | .mk (.var (.global s (some n))) t c l =>
    match r.owners[s]? with
    | some (isF, own) => lowerShared isF (r.sym s) (mapQT r own) (mapQT r t) l
    | none => .mk (.var (.global (r.sym s) (some n))) (mapQT r t) c l
  | .mk n t c l =>
    let x : Expr := .mk (mapN r n) (mapQT r t) c l
    match r.rewrite with
    | some f => (f x).getD x
    | none => x
termination_by e => sizeOf e

def mapN (r : Remap) (n : ExprNode) : ExprNode :=
  match n with
  | .var (.global s n) => .var (.global (r.sym s) n)
  | .stringLit s => .stringLit (r.sym s)
  | .labelAddr f l => .labelAddr (r.sym f) l
  | .sizeofType t v m => .sizeofType (mapQT r t) v m
  | .alignofType t v m => .alignofType (mapQT r t) v m
  | .vlaSizeof t x => .vlaSizeof (mapQT r t) (mapE r x)
  | .conv k x c fa rp => .conv k (mapE r x) c fa rp
  | .unary op k x => .unary op k (mapE r x)
  | .logNot x => .logNot (mapE r x)
  | .arith op k a b fa => .arith op k (mapE r a) (mapE r b) fa
  | .cmp op k a b fa => .cmp op k (mapE r a) (mapE r b) fa
  | .ptrAdd a i n s => .ptrAdd (mapE r a) (mapE r i) n s
  | .ptrDiff a b n => .ptrDiff (mapE r a) (mapE r b) n
  | .vmPtrAdd a i n s => .vmPtrAdd (mapE r a) (mapE r i) (mapE r n) s
  | .vmPtrDiff a b n => .vmPtrDiff (mapE r a) (mapE r b) (mapE r n)
  | .logAnd a b => .logAnd (mapE r a) (mapE r b)
  | .logOr a b => .logOr (mapE r a) (mapE r b)
  | .cond x a b => .cond (mapE r x) (mapE r a) (mapE r b)
  | .comma a b => .comma (mapE r a) (mapE r b)
  | .deref x sb => .deref (mapE r x) sb
  | .addrOf x => .addrOf (mapE r x)
  | .member x c i => .member (mapE r x) (r.comp[c]?.getD c) i
  | .bitField x c i => .bitField (mapE r x) (r.comp[c]?.getD c) i
  | .complexPart im x => .complexPart im (mapE r x)
  | .assign a b => .assign (mapE r a) (mapE r b)
  | .compoundAssign op k a b ct tc fc fa => .compoundAssign op k (mapE r a) (mapE r b) (mapQT r ct) tc fc fa
  | .ptrCompoundAssign a i n s => .ptrCompoundAssign (mapE r a) (mapE r i) n s
  | .intPtrAddAssign a p n c => .intPtrAddAssign (mapE r a) (mapE r p) n c
  | .incDec pre inc a k ct fa => .incDec pre inc (mapE r a) k (mapQT r ct) fa
  | .ptrIncDec pre inc a n => .ptrIncDec pre inc (mapE r a) n
  | .vmPtrCompoundAssign a i n s => .vmPtrCompoundAssign (mapE r a) (mapE r i) (mapE r n) s
  | .vmPtrIncDec pre inc a n => .vmPtrIncDec pre inc (mapE r a) (mapE r n)
  | .vlaBoundExpr b x rest => .vlaBoundExpr b (mapE r x) (mapE r rest)
  | .call f args ft g => .call (mapE r f) (args.attach.map fun ⟨x, _⟩ => mapE r x) (mapFT r ft) g
  | .builtin b args n fa => .builtin b (args.attach.map fun ⟨x, _⟩ => mapE r x) n fa
  | .vaArg ap => .vaArg (mapE r ap)
  | .compoundLit n steps => .compoundLit n (steps.attach.map fun ⟨x, _⟩ => mapI r x)
  | .stmtExpr ls body v => .stmtExpr ls (body.attach.map fun ⟨x, _⟩ => mapS r x) (v.attach.map fun ⟨x, _⟩ => mapE r x)
  | .atomicLoad x o bf => .atomicLoad (mapE r x) o bf
  | .atomicStore x v o bf => .atomicStore (mapE r x) (mapE r v) o bf
  | .atomicExchange x v o bf => .atomicExchange (mapE r x) (mapE r v) o bf
  | .atomicRMW op x v old o => .atomicRMW (mapRMW r op) (mapE r x) (mapE r v) old o
  | .atomicCompareExchange x ex d w s f bf wb => .atomicCompareExchange (mapE r x) (mapE r ex) (mapE r d) w s f bf wb
  | n => n
termination_by sizeOf n

def mapI (r : Remap) : InitStep → InitStep
  | .store p v => .store (p.map (mapStep r)) (mapE r v)
  | .zero p => .zero (p.map (mapStep r))
  | .string p us n => .string (p.map (mapStep r)) us n
termination_by i => sizeOf i

def mapS (r : Remap) (s : Stmt) : Stmt :=
  match s with
  | .expr x => .expr (mapE r x)
  | .init n steps => .init n (steps.attach.map fun ⟨x, _⟩ => mapI r x)
  | .block ls body => .block ls (body.attach.map fun ⟨x, _⟩ => mapS r x)
  | .ite c t el => .ite (mapE r c) (mapS r t) (mapS r el)
  | .while c b => .while (mapE r c) (mapS r b)
  | .doWhile b c => .doWhile (mapS r b) (mapE r c)
  | .for c step b i => .for (c.attach.map fun ⟨x, _⟩ => mapE r x) (step.attach.map fun ⟨x, _⟩ => mapE r x) (mapS r b) i
  | .switch x b => .switch (mapE r x) (mapS r b)
  | .case lo hi b => .case lo hi (mapS r b)
  | .default b => .default (mapS r b)
  | .label n b => .label n (mapS r b)
  | .ret x => .ret (x.attach.map fun ⟨x, _⟩ => mapE r x)
  | .computedGoto x => .computedGoto (mapE r x)
  | .vlaBound b x => .vlaBound b (mapE r x)
  | .vlaAlloc n x al => .vlaAlloc n (mapE r x) al
  | .vlaExit ns j => .vlaExit ns (mapS r j)
  | .asm info outs ins => .asm info (outs.attach.map fun ⟨x, _⟩ => mapE r x) (ins.attach.map fun ⟨x, _⟩ => mapE r x)
  | .vmStatic x t => .vmStatic (r.sym x) (mapQT r t)
  | s => s
termination_by sizeOf s
end

def mapSI (r : Remap) : StaticInit → StaticInit
  | .scalar e => .scalar (mapE r e)
  | .array es => .array (es.attach.map fun ⟨x, _⟩ => mapSI r x)
  | .struct ms => .struct (ms.attach.map fun ⟨x, _⟩ => mapSI r x)
  | .union i v => .union i (mapSI r v)
  | si => si
termination_by si => sizeOf si

def mapItem (r : Remap) : DataItem → DataItem
  | .addr s o => .addr (r.sym s) o
  | .labelAddr f l => .labelAddr (r.sym f) l
  | it => it

def mapAttrs (r : Remap) (a : SymbolAttrs) : SymbolAttrs :=
  { a with aliasOf := a.aliasOf.map r.sym }

def mapLocal (r : Remap) (v : LocalVar) : LocalVar := { v with type := mapQT r v.type }

def mapGlobal (r : Remap) (g : GlobalVar) : GlobalVar :=
  { g with symbol := r.sym g.symbol, type := mapQT r g.type, attrs := mapAttrs r g.attrs,
           ownAttrs := g.ownAttrs.map (mapAttrs r),
           init := g.init.map fun gi => { gi with typed := mapSI r gi.typed, flat := gi.flat.map (mapItem r) } }

def mapFunction (r : Remap) (f : FunctionDecl) : FunctionDecl :=
  { f with symbol := r.sym f.symbol, type := mapFT r f.type, attrs := mapAttrs r f.attrs,
           ownAttrs := f.ownAttrs.map (mapAttrs r),
           body := f.body.map fun b =>
             { b with params := b.params.map fun p => { p with var := mapLocal r p.var, incoming := mapQT r p.incoming },
                      locals := b.locals.map (mapLocal r), body := mapS r b.body } }

/-- The layouts of the complete composites of a table, for
`Remap.atomicLayout`. -/
def compositeLayouts (cs : Array Composite) (id : Nat) : Option (Nat × Nat) :=
  match cs[id]? with
  | some c => if c.complete then some (c.size, c.align) else none
  | none => none

/-- Every atomic type of a program formed while its base, a structure or
union, was incomplete (recorded with size and alignment 0) gets the
layout GCC gives it: the base's own, once the base is complete
(`docs/AST.md`, *Atomic types*). Such a type of a base that the program
never completes keeps 0. -/
def fixAtomics (p : Program) : Program :=
  let r : Remap := { comp := #[], enum := #[], sym := id, atomicLayout := compositeLayouts p.composites }
  { p with
    composites := p.composites.map fun c => { c with members := c.members.map fun m => { m with type := mapQT r m.type } }
    globals := p.globals.map (mapGlobal r)
    functions := p.functions.map (mapFunction r)
    sharedGlobals := p.sharedGlobals.map (mapGlobal r)
    sharedFunctions := p.sharedFunctions.map (mapFunction r)
    typedefs := p.typedefs.map fun (n, q) => (n, mapQT r q) }

def qualKey (q : QualType) : String := s!"{q.quals.const}{q.quals.volatile}{q.quals.restrict}"

/-- A key for the compatibility of types across units (C11 6.2.7p1), which
equal compatible types have: a composite contained by value is compared
with its members, recursively; one reached through a pointer by its tag (it
may be incomplete in one unit), or by its members when it is untagged. An
enum is compared by its tag (or values) and compatible type. (Two complete
composites reached through pointers may have the same tag and different
members: `linkTables` compares composites with `crossCompat`.) -/
partial def typeKey (p : Program) (visiting : List Nat) (byValue : Bool) : CType → String
  | .pointer q => s!"*{qualKey q}{typeKey p visiting false q.ty}"
  | .array e n => s!"[{reprStr n}]{qualKey e}{typeKey p visiting byValue e.ty}"
  | .function (.mk ret ps v pr) =>
    s!"fn({",".intercalate (ps.map fun q => typeKey p visiting false q.ty)}{if v then ",..." else ""}{if pr then "" else "?"})" ++
      typeKey p visiting false ret.ty
  | .composite id => match p.composites[id]? with
    | some c =>
      let kw := if c.isUnion then "union" else "struct"
      match c.tag with
      | some t =>
        if byValue && c.complete && !visiting.contains id then s!"{kw} {t} " ++ membersKey p (id :: visiting) c
        else s!"{kw} {t}"
      | none => if visiting.contains id then s!"{kw} <recursive>" else s!"{kw} " ++ membersKey p (id :: visiting) c
    | none => "?"
  | .enum id => match p.enums[id]? with
    | some e => s!"enum {e.tag.getD (reprStr e.enumerators)}"
    | none => "?"
  | .atomic b _ _ => s!"_Atomic({typeKey p visiting byValue b})"
  | t => reprStr t
where
  membersKey (p : Program) (visiting : List Nat) (c : Composite) : String :=
    s!"\{{c.size},{c.align}|" ++ ";".intercalate (c.members.toList.map fun m =>
      s!"{m.name.getD ""}:{qualKey m.type}{typeKey p visiting true m.type.ty}:{m.offset}:{m.bitField.map (·.width)}") ++ "}"

/-- The key of a complete composite: its kind, tag and members, those of
the composites it contains by value included. -/
def compositeKey (p : Program) (id : Nat) : String :=
  match p.composites[id]? with
  | some c => s!"{c.isUnion}|{c.tag.getD ""}|" ++ typeKey.membersKey p [id] c
  | none => ""

/-- The key of an enum with its enumerators, in any order (C11 6.2.7p1:
the members of two compatible enumerations have the same values). -/
def enumKey (e : EnumInfo) : String :=
  s!"{e.tag.getD ""}|{reprStr e.compatible}|{e.fixedUnderlying}|{reprStr (e.enumerators.qsort (·.1 < ·.1))}"

/-- Whether an enum entry is only a forward declaration (`enum E;`, or C23
`enum E : T;`), which another unit's definition completes. -/
def enumForward (e : EnumInfo) : Bool := e.tag.isSome && (!e.complete || e.enumerators.isEmpty)

/-- Pairs of composites, of the unit `pu` and of the unit `pv`. -/
abbrev CompPairs := Std.HashSet (Nat × Nat)

/-- The pairs of `a` and those of `b`. -/
def unionPairs (a b : CompPairs) : CompPairs :=
  if b.isEmpty then a else if a.isEmpty then b else b.fold (·.insert ·) a

/-- Both: the pairs of both, or none if either is. -/
def andPairs : Option CompPairs → Option CompPairs → Option CompPairs
  | some a, some b => some (unionPairs a b)
  | _, _ => none

/-- What the checks of `crossCompat` compare: the types of the units `pu`
and `pv`, identical ones only with `strict`. The pairs of their composites
already found compatible or incompatible are not part of it: they are the
worklist's (`crossCompatC`), so that the memo of the walks (`crossCM`),
which is of a `CrossCtx`, holds for every check of the two units in a link
(issue #645). -/
structure CrossCtx where
  strict : Bool
  pu : Program
  pv : Program

/-- The conditions on two function types with return types `r` and `r'`,
parameters `ps` and `ps'`, variadic `v` and `v'`, and prototyped `pr` and
`pr'`, besides the compatibility of their return types and (when both are
prototypes) of their parameter types (`crossF`): identically qualified
return types; when both are prototypes or with `strict`, the same number of
parameters, variadic or not alike, and prototypes or not alike; and a
prototype against a function type without one (6.7.6.3p15) is not variadic
and has parameter types that the default argument promotions leave
unchanged. -/
def crossFHead (x : CrossCtx) (r r' : QualType) (ps ps' : List QualType) (v v' pr pr' : Bool) : Bool :=
  r.quals.cvr == r'.quals.cvr &&
    if x.strict || (pr && pr') then ps.length == ps'.length && v == v' && pr == pr'
    else if pr then !v && ps.all (linkPromotionInvariant x.pu.enums ·.ty)
    else if pr' then !v' && ps'.all (linkPromotionInvariant x.pv.enums ·.ty)
    else true

/-- Composite `i` of `pu` against composite `j` of `pv` (`crossC`): of the
same kind and tag (or both untagged); a tagged one incomplete in either unit
is compatible with any of its tag (which binds it to the completion,
`linkTables`; with `strict`, only when it is incomplete in both), the pair
needing nothing more; otherwise the pair itself (which the worklist of
`crossCompatC` skips if it is known already, and fails on if it is known
incompatible). -/
def crossComp (x : CrossCtx) (i j : Nat) : Option CompPairs :=
  match x.pu.composites[i]?, x.pv.composites[j]? with
  | some c, some d =>
    if c.isUnion != d.isUnion || c.tag != d.tag then none
    else if c.tag.isSome && (!c.complete || !d.complete) then
      if !x.strict || c.complete == d.complete then some {} else none
    else some (({} : CompPairs).insert (i, j))
  | _, _ => none

/-- Two enumerations: by tag when either is only declared (the forward
declaration is bound to the definition, `linkTables`), and otherwise the
same tag, compatible type and enumerators, in any order, the key by which
they share an entry (`enumKey`). -/
def crossEnum (x : CrossCtx) (i j : Nat) : Bool :=
  match x.pu.enums[i]?, x.pv.enums[j]? with
  | some e, some f =>
    if enumForward e || enumForward f then e.tag.isSome && e.tag == f.tag else enumKey e == enumKey f
  | _, _ => false

mutual
/-- The compatibility of a type of `pu` and a type of `pv`, relative to
their composites (see `crossCompat`): `none` when they are not compatible
whatever their composites, and otherwise the pairs of composites (not
tagged and incomplete, `crossComp`) whose compatibility makes
them compatible. The specification, by structural recursion; `crossCM`
decides it, with the sets as trees (`crossT`, `crossT_toSet`). -/
def crossC (x : CrossCtx) : CType → CType → Option CompPairs
  | .pointer (.mk t q _), .pointer (.mk t' q' _) => if q.cvr == q'.cvr then crossC x t t' else none
  | .array (.mk t q _) n, .array (.mk t' q' _) n' =>
    -- 6.7.6.2p6: lengths that are not both constants.
    if q.cvr != q'.cvr then none
    else if n != n' && (x.strict || n.isFixedLen && n'.isFixedLen) then none
    else crossC x t t'
  | .function f, .function g => crossF x f g
  | .composite i, .composite j => crossComp x i j
  | .enum i, .enum j => if crossEnum x i j then some {} else none
  -- 6.7.2.2p4: an enumerated type and its compatible integer type.
  | .enum e, .int k => if !x.strict && (x.pu.enums[e]?.map (·.compatible)) == some k then some {} else none
  | .int k, .enum e => if !x.strict && (x.pv.enums[e]?.map (·.compatible)) == some k then some {} else none
  | .atomic a _ _, .atomic b _ _ => crossC x a b
  -- Two types without components, the same; types of different kinds.
  | a, b => if a.same b then some {} else none
termination_by structural a => a

def crossQ (x : CrossCtx) : QualType → QualType → Option CompPairs
  | .mk t _ _, .mk t' _ _ => crossC x t t'
termination_by structural a => a

def crossF (x : CrossCtx) : FunType → FunType → Option CompPairs
  | .mk r ps v pr, .mk r' ps' v' pr' =>
    if crossFHead x r r' ps ps' v v' pr pr' then
      if pr && pr' then crossL x (crossQ x r r') ps ps' else crossQ x r r'
    else none
termination_by structural f => f

/-- `acc` and the parameters, pairwise (the qualifiers of parameters do not
take part, 6.7.6.3p15). -/
def crossL (x : CrossCtx) (acc : Option CompPairs) : List QualType → List QualType → Option CompPairs
  | .mk t _ _ :: as, .mk t' _ _ :: bs => crossL x (andPairs acc (crossC x t t')) as bs
  | _, _ => acc
termination_by structural l => l
end

theorem crossL_none (x : CrossCtx) : ∀ l l' : List QualType, crossL x none l l' = none
  | .mk t _ _ :: as, .mk t' _ _ :: bs => by simp only [crossL, andPairs]; exact crossL_none x as bs
  | [], _ => by simp [crossL]
  | _ :: _, [] => by simp [crossL]

/-! #### The pairs as trees, shared

A set of pairs for each pair of function types in the memo of `crossCM`
would hold every pair below it: quadratic in all when each level of a chain
of function types adds a pair of composites (issue #636). The walks build
the sets instead as trees (`PairTree`; `crossT`, which is `crossC` with
trees, `crossT_toSet`), in which the result of a pair of function types
met again is the tree that the memo records (`PairTree.shared`), shared
rather than copied; and `crossCompatC` adds the pairs of a tree to its
worklist (`PairTree.addTo`) through a memo of the shared nodes added so
far, by address (`VisitMemo`), and one of those all of whose pairs the
checks before found compatible (`CrossCache.visited`), so that each is
visited once in a link. -/

/-- A set of pairs of composites (`toSet`), as a tree whose nodes can be
shared: `shared` marks the result of a pair of function types that the
memo of `crossCM` records, which other trees may contain too. -/
inductive PairTree where
  | nil
  | leaf (p : Nat × Nat)
  | node (a b : PairTree)
  | shared (t : PairTree)
  deriving Inhabited, DecidableEq

/-- The pairs of a tree. -/
def PairTree.toSet : PairTree → CompPairs
  | .nil => {}
  | .leaf p => ({} : CompPairs).insert p
  | .node a b => unionPairs a.toSet b.toSet
  | .shared t => t.toSet

/-- `t`, marked `shared` unless it is empty (`crossT`). -/
def PairTree.share : PairTree → PairTree
  | .nil => .nil
  | t => .shared t

theorem PairTree.toSet_share (t : PairTree) : t.share.toSet = t.toSet := by
  cases t <;> rfl

/-- `andPairs` of trees: a node of both, or `a` where `b` is empty. -/
def andTrees : Option PairTree → Option PairTree → Option PairTree
  | some a, some .nil => some a
  | some a, some b => some (.node a b)
  | _, _ => none

theorem andTrees_toSet (a b : Option PairTree) :
    (andTrees a b).map PairTree.toSet = andPairs (a.map PairTree.toSet) (b.map PairTree.toSet) := by
  rcases a with _ | a <;> rcases b with _ | (_ | _ | _ | _) <;>
    first | rfl | simp [andTrees, andPairs, PairTree.toSet, unionPairs]

/-- `crossComp` as a tree. -/
def crossCompT (x : CrossCtx) (i j : Nat) : Option PairTree :=
  match x.pu.composites[i]?, x.pv.composites[j]? with
  | some c, some d =>
    if c.isUnion != d.isUnion || c.tag != d.tag then none
    else if c.tag.isSome && (!c.complete || !d.complete) then
      if !x.strict || c.complete == d.complete then some .nil else none
    else some (.leaf (i, j))
  | _, _ => none

theorem crossCompT_toSet (x : CrossCtx) (i j : Nat) :
    (crossCompT x i j).map PairTree.toSet = crossComp x i j := by
  unfold crossCompT crossComp
  split <;> (repeat' split) <;> simp_all [PairTree.toSet]

mutual
/-- `crossC` with trees (`crossT_toSet`), which `crossCM` decides: a pair
of function types that it records in its memo, those it does not follow
directly (`linkDirect`, of both: a function type without a prototype
against a wide prototype is checked against each of its parameters,
`crossFHead`), is a `shared` tree (`PairTree.share`). -/
def crossT (x : CrossCtx) : CType → CType → Option PairTree
  | .pointer (.mk t q _), .pointer (.mk t' q' _) => if q.cvr == q'.cvr then crossT x t t' else none
  | .array (.mk t q _) n, .array (.mk t' q' _) n' =>
    if q.cvr != q'.cvr then none
    else if n != n' && (x.strict || n.isFixedLen && n'.isFixedLen) then none
    else crossT x t t'
  | .function f, .function g =>
    if linkDirect f && linkDirect g then crossFT x f g else (crossFT x f g).map .share
  | .composite i, .composite j => crossCompT x i j
  | .enum i, .enum j => if crossEnum x i j then some .nil else none
  | .enum e, .int k => if !x.strict && (x.pu.enums[e]?.map (·.compatible)) == some k then some .nil else none
  | .int k, .enum e => if !x.strict && (x.pv.enums[e]?.map (·.compatible)) == some k then some .nil else none
  | .atomic a _ _, .atomic b _ _ => crossT x a b
  | a, b => if a.same b then some .nil else none
termination_by structural a => a

def crossQT (x : CrossCtx) : QualType → QualType → Option PairTree
  | .mk t _ _, .mk t' _ _ => crossT x t t'
termination_by structural a => a

def crossFT (x : CrossCtx) : FunType → FunType → Option PairTree
  | .mk r ps v pr, .mk r' ps' v' pr' =>
    if crossFHead x r r' ps ps' v v' pr pr' then
      if pr && pr' then crossLT x (crossQT x r r') ps ps' else crossQT x r r'
    else none
termination_by structural f => f

def crossLT (x : CrossCtx) (acc : Option PairTree) : List QualType → List QualType → Option PairTree
  | .mk t _ _ :: as, .mk t' _ _ :: bs => crossLT x (andTrees acc (crossT x t t')) as bs
  | _, _ => acc
termination_by structural l => l
end

mutual
/-- The trees of `crossT` are of the sets of `crossC`. -/
theorem crossT_toSet (x : CrossCtx) (a b : CType) :
    (crossT x a b).map PairTree.toSet = crossC x a b := by
  unfold crossT
  split
  next t _ _ t' _ _ => simp only [crossC]; split <;> simp [crossT_toSet x t t']
  next t _ _ _ t' _ _ _ =>
    simp only [crossC]
    split
    · rfl
    · split
      · rfl
      · exact crossT_toSet x t t'
  next f g =>
    simp only [crossC]
    split
    · exact crossFT_toSet x f g
    · rw [Option.map_map, show PairTree.toSet ∘ PairTree.share = PairTree.toSet from
        funext PairTree.toSet_share]
      exact crossFT_toSet x f g
  next i j => simp only [crossC]; exact crossCompT_toSet x i j
  next => simp only [crossC]; split <;> rfl
  next => simp only [crossC]; split <;> rfl
  next => simp only [crossC]; split <;> rfl
  next a' _ _ b' _ _ => simp only [crossC]; exact crossT_toSet x a' b'
  next =>
    have h : crossC x a b = if a.same b then some {} else none := by
      unfold crossC
      split
      all_goals first
        | rfl
        | (exfalso; solve_by_elim)
    rw [h]
    split <;> rfl
termination_by sizeOf a

theorem crossQT_toSet (x : CrossCtx) : ∀ a b : QualType,
    (crossQT x a b).map PairTree.toSet = crossQ x a b
  | .mk t _ _, .mk t' _ _ => by simp only [crossQT, crossQ]; exact crossT_toSet x t t'
termination_by a => sizeOf a

theorem crossFT_toSet (x : CrossCtx) : ∀ f g : FunType,
    (crossFT x f g).map PairTree.toSet = crossF x f g
  | .mk r ps v pr, .mk r' ps' v' pr' => by
    simp only [crossFT, crossF]
    split
    · split
      · rw [crossLT_toSet x _ ps ps', crossQT_toSet x r r']
      · exact crossQT_toSet x r r'
    · rfl
termination_by f => sizeOf f

theorem crossLT_toSet (x : CrossCtx) (acc : Option PairTree) : ∀ l l' : List QualType,
    (crossLT x acc l l').map PairTree.toSet = crossL x (acc.map PairTree.toSet) l l'
  | .mk t _ _ :: as, .mk t' _ _ :: bs => by
    simp only [crossLT, crossL]
    rw [crossLT_toSet x _ as bs, andTrees_toSet, crossT_toSet x t t']
  | [], _ => by simp [crossLT, crossL]
  | _ :: _, [] => by simp [crossLT, crossL]
termination_by l => sizeOf l
end

theorem crossLT_none (x : CrossCtx) : ∀ l l' : List QualType, crossLT x none l l' = none
  | .mk t _ _ :: as, .mk t' _ _ :: bs => by simp only [crossLT, andTrees]; exact crossLT_none x as bs
  | [], _ => by simp [crossLT]
  | _ :: _, [] => by simp [crossLT]

/-- The memo of `crossT`: pairs of function types, by the pair of their
addresses (`PairMemo`). -/
abbrev CrossMemo (x : CrossCtx) := PairMemo (crossT x)

mutual
/-- `crossT`, through the memo of pairs of function types other than those
it follows directly (`linkDirect`), so that a pair of nodes met along
several paths (typedefs of function types each taking and returning the one
before, issue #620; a wide prototype that many members share, issue #639)
is compared once, and its tree is the memo's, shared.
There is no pointer-equality shortcut: the types are of two units, whose
numbers differ. (Each a `partial def` whose result carries its proof.) -/
partial def crossCM (x : CrossCtx) (S : Squash (CrossMemo x)) (a b : CType) :
    PairRes (crossT x) (crossT x a b) :=
  match ha : a, hb : b with
  | .pointer (.mk t q w), .pointer (.mk t' q' w') =>
    if h : (q.cvr == q'.cvr) = true then
      let r := crossCM x S t t'
      ⟨r.1, by rw [r.2]; simp [crossT, h]⟩
    else ⟨(S, none), by simp [crossT, h]⟩
  | .array (.mk t q w) n, .array (.mk t' q' w') n' =>
    if h : (q.cvr != q'.cvr || n != n' && (x.strict || n.isFixedLen && n'.isFixedLen)) = true then
      ⟨(S, none), by
        simp only [Bool.or_eq_true] at h
        rcases h with h | h <;> simp [crossT, h]⟩
    else
      let r := crossCM x S t t'
      ⟨r.1, by
        simp only [Bool.or_eq_true, not_or] at h
        rw [r.2]; simp [crossT, h.1, h.2]⟩
  | .function f, .function g =>
    if h : (linkDirect f && linkDirect g) = true then ⟨(S, crossFT x f g), by simp [crossT, h]⟩
    else
      let r := PairMemo.through S a b fun S =>
        let r := crossFM x S f g
        ⟨(r.1.1, r.1.2.map .share), by rw [r.2, ha, hb]; simp [crossT, h]⟩
      ⟨r.1, by rw [r.2, ha, hb]⟩
  | .atomic a' _ _, .atomic b' _ _ =>
    let r := crossCM x S a' b'
    ⟨r.1, by rw [r.2]; simp [crossT]⟩
  | a, b => ⟨(S, crossT x a b), rfl⟩

partial def crossQM (x : CrossCtx) (S : Squash (CrossMemo x)) (a b : QualType) :
    PairRes (crossT x) (crossQT x a b) :=
  match a, b with
  | .mk t _ _, .mk t' _ _ =>
    let r := crossCM x S t t'
    ⟨r.1, by rw [r.2]; simp [crossQT]⟩

partial def crossFM (x : CrossCtx) (S : Squash (CrossMemo x)) (f g : FunType) :
    PairRes (crossT x) (crossFT x f g) :=
  match f, g with
  | .mk r ps v pr, .mk r' ps' v' pr' =>
    if h : crossFHead x r r' ps ps' v v' pr pr' = true then
      let rr := crossQM x S r r'
      if hp : (pr && pr') = true then
        let rl := crossLM x rr.1.1 rr.1.2 ps ps'
        ⟨rl.1, by rw [rl.2, rr.2]; simp only [crossFT, h, hp, ite_true]⟩
      else ⟨rr.1, by rw [rr.2]; simp only [crossFT, h, hp, ite_true]; rfl⟩
    else ⟨(S, none), by simp [crossFT, h]⟩

/-- `crossLT`, tail recursive (a prototype may have very many parameters),
stopping at the first incompatible pair. -/
partial def crossLM (x : CrossCtx) (S : Squash (CrossMemo x)) (acc : Option PairTree) :
    (l l' : List QualType) → PairRes (crossT x) (crossLT x acc l l')
  | .mk t q w :: as, .mk t' q' w' :: bs =>
    match hacc : acc with
    | none => ⟨(S, none), (crossLT_none x _ _).symm⟩
    | some _ =>
      let r := crossCM x S t t'
      let rs := crossLM x r.1.1 (andTrees acc r.1.2) as bs
      ⟨rs.1, by rw [rs.2, r.2, hacc]; simp only [crossLT]⟩
  | [], l' => ⟨(S, acc), by simp [crossLT]⟩
  | l@(_ :: _), [] => ⟨(S, acc), by cases l <;> simp [crossLT]⟩
end

/-- The worklist of `crossCompatC`: the pairs of composites met (`seen`),
besides those known compatible already (the `K` of `met`, which the
worklist does not hold: it is the link's, extended in place when the check
succeeds), the pair whose members reached each one (`parent`), and those
still to be compared (`todo`). -/
structure CrossWork where
  seen : CompPairs
  parent : Std.HashMap (Nat × Nat) (Nat × Nat)
  todo : Array (Nat × Nat)

/-- The pair `p` is met: known compatible already (`K`) or met by the
check. -/
@[inline] def CrossWork.met (K : CompPairs) (w : CrossWork) (p : Nat × Nat) : Bool :=
  K.contains p || w.seen.contains p

/-- The pairs of `t` added to the worklist `w`, in order, as reached by
the members of the pair `c`: each not met before (`met`, those of `K`
included). The specification, which follows the tree; `PairTree.addM`
visits each node once. -/
def PairTree.addTo (K : CompPairs) (c : Nat × Nat) : PairTree → CrossWork → CrossWork
  | .nil, w => w
  | .leaf p, w =>
    if w.met K p then w else ⟨w.seen.insert p, w.parent.insert p c, w.todo.push p⟩
  | .node a b, w => b.addTo K c (a.addTo K c w)
  | .shared t, w => t.addTo K c w

/-- Every pair of `t` is in `s`. -/
def PairTree.Covered (s : Nat × Nat → Bool) : PairTree → Prop
  | .nil => True
  | .leaf p => s p = true
  | .node a b => a.Covered s ∧ b.Covered s
  | .shared t => t.Covered s

theorem PairTree.Covered.mono {s s' : Nat × Nat → Bool} (h : ∀ p, s p = true → s' p = true) :
    ∀ {t : PairTree}, t.Covered s → t.Covered s'
  | .nil, _ => trivial
  | .leaf p, hc => h p hc
  | .node _ _, hc => ⟨hc.1.mono h, hc.2.mono h⟩
  | .shared t, hc => PairTree.Covered.mono h (t := t) hc

/-- `addTo` keeps the pairs met. -/
theorem PairTree.addTo_mono (K : CompPairs) (c : Nat × Nat) :
    ∀ (t : PairTree) (w : CrossWork) (p : Nat × Nat),
      w.met K p = true → (t.addTo K c w).met K p = true
  | .nil, _, _, h => h
  | .leaf q, w, p, h => by
    simp only [PairTree.addTo]
    split
    · exact h
    · simp only [CrossWork.met, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · simp [Std.HashSet.contains_insert, h]
  | .node a b, w, p, h => addTo_mono K c b _ p (addTo_mono K c a w p h)
  | .shared t, w, p, h => addTo_mono K c t w p h

/-- After `addTo`, every pair of the tree is met. -/
theorem PairTree.addTo_covered (K : CompPairs) (c : Nat × Nat) :
    ∀ (t : PairTree) (w : CrossWork), t.Covered ((t.addTo K c w).met K)
  | .nil, _ => trivial
  | .leaf q, w => by
    simp only [PairTree.addTo, PairTree.Covered]
    split
    · assumption
    · simp [CrossWork.met, Std.HashSet.contains_insert]
  | .node a b, w =>
    ⟨(addTo_covered K c a w).mono (addTo_mono K c b _), addTo_covered K c b _⟩
  | .shared t, w => addTo_covered K c t w

/-- `addTo` of a tree whose pairs are all met already does nothing. -/
theorem PairTree.addTo_of_covered (K : CompPairs) (c : Nat × Nat) :
    ∀ (t : PairTree) (w : CrossWork), t.Covered (w.met K) → t.addTo K c w = w
  | .nil, _, _ => rfl
  | .leaf q, w, h => by simp only [PairTree.addTo]; simp only [PairTree.Covered] at h; simp [h]
  | .node a b, w, h => by
    simp only [PairTree.addTo]
    rw [addTo_of_covered K c a w h.1, addTo_of_covered K c b w h.2]
  | .shared t, w, h => addTo_of_covered K c t w h

/-- `addTo` of each tree of `bs` in turn. -/
def PairTree.addAll (K : CompPairs) (c : Nat × Nat) (bs : List PairTree) (w : CrossWork) : CrossWork :=
  bs.foldl (fun w b => b.addTo K c w) w

/-- The left spine of a tree, before `acc`: a tree that is not a node (the
leftmost), and the right children of the nodes above it, from the bottom
up (a left-deep tree, `crossLT`'s of a prototype of many parameters, as a
list, which `addML` follows without recursion). -/
def PairTree.spine : PairTree → List PairTree → PairTree × List PairTree
  | .node a b, acc => spine a (b :: acc)
  | t, acc => (t, acc)

theorem PairTree.spine_addTo (K : CompPairs) (c : Nat × Nat) :
    ∀ (t : PairTree) (acc : List PairTree) (w : CrossWork),
      addAll K c (t.spine acc).2 ((t.spine acc).1.addTo K c w) = addAll K c acc (t.addTo K c w)
  | .node a b, acc, w => by simp only [spine]; rw [spine_addTo K c a (b :: acc) w]; rfl
  | .nil, _, _ | .leaf _, _, _ | .shared _, _, _ => rfl

/-- Equality of trees by their address in memory, with structural equality
as the fallback the proofs need (never taken by `VisitMemo.get`). -/
@[inline] def PairTree.ptrSame (e t : PairTree) : Bool :=
  withPtrEq e t (fun _ => decide (e = t)) (fun h => by simp [h])

theorem PairTree.ptrSame_eq {e t : PairTree} (h : PairTree.ptrSame e t = true) : e = t := by
  simp only [PairTree.ptrSame, withPtrEq] at h
  exact of_decide_eq_true h

/-- The shared nodes of trees whose pairs are all in `s` (met by a
worklist, `CrossWork.met`, or known compatible, `CrossCache`), by their
addresses, with the nodes, which keep the addresses from being reused (the
memo of `crossCM` keeps them too). -/
structure VisitMemo (s : Nat × Nat → Bool) where
  m : Std.HashMap UInt64 PairTree
  ok : ∀ (k : UInt64) (e : PairTree), m[k]? = some e → e.Covered s

instance (s : Nat × Nat → Bool) : Inhabited (Squash (VisitMemo s)) :=
  ⟨Squash.mk ⟨{}, fun _ _ he => by simp at he⟩⟩

/-- Whether `t` is recorded under key `k`, checked by the pointer-equality
shortcut of `ptrSame`, which holds at once (as for `PairMemo.get`). -/
def VisitMemo.get {s : Nat × Nat → Bool} (M : VisitMemo s) (k : UInt64) (t : PairTree) :
    Option (PLift (t.Covered s)) :=
  match h : M.m[k]? with
  | some e => if hs : PairTree.ptrSame e t then some ⟨PairTree.ptrSame_eq hs ▸ M.ok k e h⟩ else none
  | none => none

/-- Record `t`, whose pairs are in `s`, under key `k`. -/
def VisitMemo.set {s : Nat × Nat → Bool} (M : VisitMemo s) (k : UInt64) (t : PairTree)
    (h : t.Covered s) : VisitMemo s :=
  ⟨M.m.insert k t, fun k' e he => by
    simp only [Std.HashMap.getElem?_insert] at he
    split at he
    next => simp only [Option.some.injEq] at he; rw [← he]; exact h
    next => exact M.ok k' e he⟩

/-- The memo of more pairs. -/
def VisitMemo.mono {s s' : Nat × Nat → Bool} (h : ∀ p, s p = true → s' p = true)
    (M : VisitMemo s) : VisitMemo s' :=
  ⟨M.m, fun k e he => (M.ok k e he).mono h⟩

/-- The nodes of `L` added to `M`, both of whose pairs are in `s'`: in
time linear in the nodes of `L`, `M` extended in place. -/
def VisitMemo.merge {s s' : Nat × Nat → Bool} (M : VisitMemo s') (L : VisitMemo s)
    (h : ∀ p, s p = true → s' p = true) : VisitMemo s' :=
  L.m.toList.attach.foldl (fun M ⟨(k, e), hm⟩ =>
    M.set k e ((L.ok k e (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hm)).mono h)) M

/-- A worklist with the memo of the nodes added to it. -/
abbrev CrossWorkM (K : CompPairs) := (w : CrossWork) × Squash (VisitMemo (w.met K))

/-- What `addM` returns: the worklist that is `x`, and its memo. -/
abbrev AddRes (K : CompPairs) (x : CrossWork) := { r : CrossWorkM K // r.1 = x }

instance (K : CompPairs) (x : CrossWork) : Subsingleton (AddRes K x) :=
  ⟨fun ⟨⟨a, A⟩, ha⟩ ⟨⟨b, B⟩, hb⟩ => by
    simp only at ha hb; subst ha; subst hb; rw [Subsingleton.elim A B]⟩

instance (K : CompPairs) (x : CrossWork) : Inhabited (AddRes K x) := ⟨⟨⟨x, default⟩, rfl⟩⟩

/-- A pair known compatible is met. -/
theorem CrossWork.met_of_known {K : CompPairs} (w : CrossWork) :
    ∀ p, K.contains p = true → w.met K p = true :=
  fun _ h => by simp [CrossWork.met, h]

mutual
/-- `t.addTo K c w`, through the memo `V` of the shared nodes added before,
whose pairs are all met already, and the memo `P` of those whose pairs are
all known compatible (`CrossCache.visited`, of the checks before, read
only): each shared node is visited once in a link, and a left spine of
nodes is followed as a list (`spine`, `addML`), so that the depth of the
recursion is that of the nesting of the trees in each other, not the
length of a spine. (Each a `partial def` whose result carries its
proof.) -/
partial def PairTree.addM (K : CompPairs) (P : Squash (VisitMemo (fun p => K.contains p)))
    (c : Nat × Nat) (t : PairTree) (w : CrossWork)
    (V : Squash (VisitMemo (w.met K))) : AddRes K (t.addTo K c w) :=
  match ht : t with
  | .nil => ⟨⟨w, V⟩, rfl⟩
  | .leaf p =>
    ⟨⟨PairTree.addTo K c (.leaf p) w,
      Squash.lift V fun M => Squash.mk (M.mono (PairTree.addTo_mono K c (.leaf p) w))⟩, rfl⟩
  | .node a b =>
    let sp := a.spine [b]
    let r := sp.1.addM K P c w V
    let rs := PairTree.addML K P c sp.2 r.1.1 r.1.2
    ⟨rs.1, by rw [rs.2, r.2, PairTree.spine_addTo]; rfl⟩
  | .shared t' =>
    withPtrAddr t (fun u =>
      let k := PairMemo.key u
      Squash.lift P fun MP =>
        match MP.get k t with
        | some h =>
          ⟨⟨w, V⟩, (PairTree.addTo_of_covered K c _ w
            ((ht ▸ h.down).mono (CrossWork.met_of_known w))).symm⟩
        | none =>
          Squash.lift V fun M =>
            match M.get k t with
            | some h => ⟨⟨w, V⟩, (PairTree.addTo_of_covered K c _ w (ht ▸ h.down)).symm⟩
            | none =>
              let r := t'.addM K P c w V
              have hc : t.Covered (r.1.1.met K) := by
                rw [r.2, ht]; exact PairTree.addTo_covered K c t' w
              ⟨⟨r.1.1, Squash.lift r.1.2 fun M' => Squash.mk (M'.set k t hc)⟩, by rw [r.2]; rfl⟩)
      (fun _ _ => Subsingleton.elim _ _)

/-- `addAll K c bs w`, each tree through `addM`: tail recursive. -/
partial def PairTree.addML (K : CompPairs) (P : Squash (VisitMemo (fun p => K.contains p)))
    (c : Nat × Nat) (bs : List PairTree) (w : CrossWork)
    (V : Squash (VisitMemo (w.met K))) : AddRes K (PairTree.addAll K c bs w) :=
  match bs with
  | [] => ⟨⟨w, V⟩, rfl⟩
  | b :: bs' =>
    let r := b.addM K P c w V
    let rs := PairTree.addML K P c bs' r.1.1 r.1.2
    ⟨rs.1, by rw [rs.2, r.2]; rfl⟩
end

/-- What a link knows of the compatibility of the composites of a pair of
units (`pu`, `pv`, in one sense, `strict` or not, `x`), which each check
of the pair (`crossCompatC`) starts from and extends: the memo of the
walks (`crossCM`), the pairs of composites found compatible (`known`) and
incompatible (`failed`), and the shared nodes of trees all of whose pairs
are known compatible (`visited`). So that a pair of nodes that several
checks reach (a wide prototype that the members of many structures share)
is compared and visited once in the link, not once per check: quadratic
in the structures, each check starting from memos of its own (issue
#645). -/
structure CrossCache where
  x : CrossCtx
  memo : Squash (CrossMemo x)
  known : CompPairs
  failed : CompPairs
  visited : Squash (VisitMemo (fun p => known.contains p))

/-- Nothing known yet but `known` and `failed`. -/
def CrossCache.new (strict : Bool) (pu pv : Program) (known failed : CompPairs := {}) : CrossCache :=
  ⟨{ strict, pu, pv }, default, known, failed, default⟩

/-- The pairs of `K` and those of `s`, `K` extended in place. -/
def CrossCache.extend (K s : CompPairs) : CompPairs := K.insertMany s.toList

theorem CrossCache.extend_contains (K s : CompPairs) (p : Nat × Nat) :
    (CrossCache.extend K s).contains p = (K.contains p || s.contains p) := by
  simp only [CrossCache.extend, Std.HashSet.contains_insertMany_list, Std.HashSet.contains_toList]

/-- The compatibility of composite `i` of unit `pu` and composite `j` of
unit `pv` (C11 6.2.7p1; the check that `linkKey`'s key only approximates):
two structures or unions of the same kind and tag (or both untagged) whose
members, in order (for unions, by name and the unnamed ones in their order,
`linkedMemberPairs`), have the same names, offsets, widths and qualifiers
and compatible types, those reached through pointers included; a tagged one
incomplete in either unit is compatible with any of its tag (which binds it
to the completion, `linkTables`). Types that C makes compatible but that
are not the same are compatible: an array of unknown length and one of a
constant length (6.7.6.2p6), a function type without a prototype and a
prototype whose parameter types the default argument promotions leave
unchanged (6.7.6.3p15), an enumerated type and its compatible integer type
(6.7.2.2p4). Two compatible composites that are not the same type stay two
entries, which list each other (`Composite.linkedCompatible`): the entry
that two composites share has one list of members, of the types of one
unit, which must be each unit's own (the checker compares a member's type
with the type of the access, `Check.WellTyped`), and the units refer to
members by position, so that each unit's objects keep their own types
(issue #577).

`strict` checks instead that the two types are identical: the same types,
members in the same order, and a tagged composite incomplete in one unit
only when it is in the other. Identical types are compatible with the same
types, and share one entry.

The check is coinductive: every pair of composites that the members of a
pair compared reach (`crossC`) is compared in turn, once, assuming the pairs
being compared compatible, so that a recursive type (a structure with a
pointer to itself) terminates; the check succeeds when no mismatch is found
under those assumptions, which then all hold, and returns those pairs. A
mismatch does not depend on the assumptions, and makes the pair compared
incompatible, and so every pair that reached it: on failure, the check
returns those pairs. The pairs of `C.known` and `C.failed` (found
compatible, or not, by the checks before, `crossCompatMemo`) are not
compared again (a member reaching a pair of `C.failed` fails the check at
once, before the members after it); the pairs of types of the members go
through the memo of pairs of function types (`crossCM`) of every check of
the two units, each once in the link; the pairs they reach, trees whose subtrees the memo
shares, are added to the worklist through the memo of the shared nodes
added (`PairTree.addM`), each once, and not at all if they are all known
compatible (`C.visited`, which a check that succeeds extends with the
nodes it added). So the checks of a link take time and memory linear in
the nodes of the types compared (issues #636, #639 and #645; a function
type that the memo does not record, `linkDirect`, is compared again at
each use, in constant time). Returns the result, the pairs found
(compatible, besides `C.known`, or the incompatible pairs), and the cache
extended with them. -/
def crossCompatC (C : CrossCache) (i j : Nat) : Bool × CompPairs × CrossCache := Id.run do
  let ⟨x, S₀, K, F, P⟩ := C
  if K.contains (i, j) then return (true, {}, ⟨x, S₀, K, F, P⟩)
  if F.contains (i, j) then return (false, {}, ⟨x, S₀, K, F, P⟩)
  let some first := crossComp x i j | return (false, {}, ⟨x, S₀, K, F, P⟩)
  if first.isEmpty then return (true, {}, ⟨x, S₀, K, F, P⟩)
  let mut S : Squash (CrossMemo x) := S₀
  let mut W : CrossWorkM K := ⟨⟨first, {}, #[(i, j)]⟩, default⟩
  let mut bad : Option (Nat × Nat) := none
  while h : W.1.todo.size > 0 do
    let (i', j') := W.1.todo[W.1.todo.size - 1]
    W := ⟨{ W.1 with todo := W.1.todo.pop }, W.2⟩
    let (some c, some d) := (x.pu.composites[i']?, x.pv.composites[j']?) | bad := some (i', j'); break
    if c.size != d.size || c.align != d.align || c.members.size != d.members.size then
      bad := some (i', j'); break
    -- The members of the same names of two unions, in any order
    -- (`linkedMemberPairs`); identical ones are in the same order.
    let some pairs := if x.strict then some (c.members.zip d.members) else linkedMemberPairs c d
      | bad := some (i', j'); break
    let mut ok := true
    for (m, n) in pairs do
      if m.name != n.name || m.type.quals.cvr != n.type.quals.cvr || m.offset != n.offset ||
          m.bitField.map (·.width) != n.bitField.map (·.width) then ok := false; break
      let r := crossCM x S m.type.ty n.type.ty
      S := r.1.1
      match r.1.2 with
      | none => ok := false; break
      | some t =>
        let n₀ := W.1.todo.size
        W := (t.addM K P (i', j') W.1 W.2).1
        -- A pair the member reached, found incompatible before (each pair
        -- added is looked at once): the check fails at once, before the
        -- members after it are walked.
        if let some q := (W.1.todo.extract n₀ W.1.todo.size).find? F.contains then
          bad := some q; break
    if bad.isSome then break
    if !ok then bad := some (i', j'); break
  match bad with
  | none =>
    let ⟨w, L⟩ := W
    let K' := CrossCache.extend K w.seen
    let hP : ∀ p, K.contains p = true → K'.contains p = true := fun p h => by
      simp [K', CrossCache.extend_contains, h]
    let hL : ∀ p, w.met K p = true → K'.contains p = true := fun p h => by
      simpa [K', CrossCache.extend_contains, CrossWork.met] using h
    let P' : Squash (VisitMemo (fun p => K'.contains p)) :=
      Squash.lift P fun MP => Squash.lift L fun ML => Squash.mk ((MP.mono hP).merge ML hL)
    return (true, w.seen, ⟨x, S, K', F, P'⟩)
  | some p =>
    -- The pair, and the pairs whose members reached it, back to `(i, j)`.
    let mut out : CompPairs := {}
    let mut p := p
    for _ in [0:W.1.seen.size] do
      out := out.insert p
      match W.1.parent[p]? with
      | some q => p := q
      | none => break
    return (false, out, ⟨x, S, K, unionPairs F out, P⟩)

/-- `crossCompatC` of a check of its own, from the pairs of `known` and
`knownFailed`: the result and the pairs found. -/
def crossCompat (strict : Bool) (pu pv : Program) (known knownFailed : CompPairs) (i j : Nat) :
    Bool × CompPairs :=
  let (ok, s, _) := crossCompatC (.new strict pu pv known knownFailed) i j
  (ok, s)

/-- What the link knows of the compatibility (`crossCompatC`) of the
composites of two units, by the pair of units (`u`, `v`) and the sense,
identical (`strict`) or compatible. One map, which the link holds only:
each cache in it is held by it only, so that a check extends it in place
(`crossCompatMemo`). -/
abbrev CompatMemo := Std.HashMap (Nat × Nat × Bool) CrossCache

/-- Whether composite `i` of unit `u` and composite `j` of unit `v` are
compatible (`crossCompatC`; identical, with `strict`), through the cache
of the two units in that sense, which the check starts from, so that no
pair is compared twice in the link: on success every pair assumed along
the way is compatible too, and on failure every pair found incompatible
is. The cache is erased from the memo while the check runs, so that it is
extended in place: two copies of a set there, one per settled pair, made
the link quadratic in the composites (issue #636), and a copy of the set
of pairs known compatible at each check, quadratic in the structures
(issue #645). -/
def crossCompatMemo (strict : Bool) (units : Array Program) (memo : CompatMemo)
    (u i v j : Nat) : Bool × CompatMemo :=
  let k := (u, v, strict)
  match memo[k]? with
  | some C =>
    if C.known.contains (i, j) then (true, memo)
    else if C.failed.contains (i, j) then (false, memo)
    else crossCompatMemo.run (memo.erase k) k C i j
  | none =>
    match units[u]?, units[v]? with
    | some pu, some pv => crossCompatMemo.run memo k (.new strict pu pv) i j
    | _, _ => (false, memo)
where
  /-- `crossCompatC` of `C`, recorded in `memo` under `k`; `memo`, from
  which `C` is erased, is an argument, evaluated before the check (a `let`
  of it is moved past the check by the compiler, so that the memo held
  `C` while the check ran, and each check copied its sets). -/
  @[noinline] run (memo : CompatMemo) (k : Nat × Nat × Bool) (C : CrossCache) (i j : Nat) :
      Bool × CompatMemo :=
    let (ok, _, C) := crossCompatC C i j
    (ok, memo.insert k C)

/-- The key of a complete composite by which `linkTables` looks for the
entries it may share: its kind, tag, size and alignment, and its members'
names, offsets and widths (a necessary condition of `crossCompat`). -/
def linkKey (p : Program) (id : Nat) : String :=
  match p.composites[id]? with
  | some c =>
    let ms := c.members.toList.map fun m => s!"{m.name.getD ""}:{m.offset}:{m.bitField.map (·.width)}"
    -- A union's members in any order (`linkedMemberPairs`).
    let ms := if c.isUnion then (ms.toArray.qsort (· < ·)).toList else ms
    s!"{c.isUnion}|{c.tag.getD ""}|{c.size},{c.align}|" ++ ";".intercalate ms
  | none => ""

/-- Whether a function provides a definition that a linker sees. -/
def strongFunction (f : FunctionDecl) : Bool :=
  f.definition == .external && f.linkage == .external

/-- What a unit's entry of the composite (or enum) table becomes. -/
inductive Slot where
  /-- A new entry of the linked table, copied from this unit's entry. -/
  | fresh (g : Nat)
  /-- An entry of the linked table that an earlier unit's entry created. -/
  | shared (g : Nat)
  /-- A forward declaration, still to be resolved. -/
  | pending
  deriving Inhabited, BEq

def Slot.id? : Slot → Option Nat
  | .fresh g | .shared g => some g
  | .pending => none

/-- Pairs of enum entries, each once, in order, with the set of them (so
that adding to them costs the pairs added, not a scan of those before). -/
abbrev EnumPairs := Array (Nat × Nat) × Std.HashSet (Nat × Nat)

/-- No pairs. -/
def EnumPairs.none : EnumPairs := (#[], {})

/-- `acc`, then the pairs of `l` not in it. -/
def mergeNew (acc l : EnumPairs) : EnumPairs :=
  l.1.foldl (fun (a, seen) p => if seen.contains p then (a, seen) else (a.push p, seen.insert p)) acc

mutual
/-- The pairs of enum entries of two units' declarations of one entity that
occupy the same positions of its type, each once, in the order of their
first positions (the return type of a function type before its
parameters). The specification, by structural recursion; `enumPairsCM`
computes it. -/
def enumPairsC : CType → CType → EnumPairs
  | .pointer (.mk t _ _), .pointer (.mk t' _ _) => enumPairsC t t'
  | .array (.mk t _ _) _, .array (.mk t' _ _) _ => enumPairsC t t'
  | .atomic a _ _, .atomic b _ _ => enumPairsC a b
  | .function f, .function g => enumPairsF f g
  | .enum i, .enum j => (#[(i, j)], ({} : Std.HashSet (Nat × Nat)).insert (i, j))
  | _, _ => .none
termination_by structural a => a

def enumPairsQ : QualType → QualType → EnumPairs
  | .mk t _ _, .mk t' _ _ => enumPairsC t t'
termination_by structural a => a

def enumPairsF : FunType → FunType → EnumPairs
  | .mk r ps _ _, .mk r' ps' _ _ => enumPairsL (enumPairsQ r r') ps ps'
termination_by structural f => f

def enumPairsL (acc : EnumPairs) : List QualType → List QualType → EnumPairs
  | .mk t _ _ :: as, .mk t' _ _ :: bs => enumPairsL (mergeNew acc (enumPairsC t t')) as bs
  | _, _ => acc
termination_by structural l => l
end

mutual
/-- `enumPairsC`, through a memo of pairs of function types other than
those it follows directly (`linkDirect`), so that a pair of nodes met
along several paths is walked once (issues #620 and #639). -/
partial def enumPairsCM (S : Squash (PairMemo enumPairsC)) (a b : CType) :
    PairRes enumPairsC (enumPairsC a b) :=
  match ha : a, hb : b with
  | .pointer (.mk t _ _), .pointer (.mk t' _ _) =>
    let r := enumPairsCM S t t'
    ⟨r.1, by rw [r.2]; simp [enumPairsC]⟩
  | .array (.mk t _ _) _, .array (.mk t' _ _) _ =>
    let r := enumPairsCM S t t'
    ⟨r.1, by rw [r.2]; simp [enumPairsC]⟩
  | .atomic a' _ _, .atomic b' _ _ =>
    let r := enumPairsCM S a' b'
    ⟨r.1, by rw [r.2]; simp [enumPairsC]⟩
  | .function f, .function g =>
    if linkDirect f then ⟨(S, enumPairsF f g), by simp [enumPairsC]⟩
    else
      let r := PairMemo.through S a b fun S =>
        let r := enumPairsFM S f g
        ⟨r.1, by rw [r.2, ha, hb]; simp [enumPairsC]⟩
      ⟨r.1, by rw [r.2, ha, hb]⟩
  | a, b => ⟨(S, enumPairsC a b), rfl⟩

partial def enumPairsFM (S : Squash (PairMemo enumPairsC)) (f g : FunType) :
    PairRes enumPairsC (enumPairsF f g) :=
  match f, g with
  | .mk (.mk t q w) ps _ _, .mk (.mk t' q' w') ps' _ _ =>
    let r := enumPairsCM S t t'
    let rl := enumPairsLM r.1.1 r.1.2 ps ps'
    ⟨rl.1, by rw [rl.2, r.2]; simp [enumPairsF, enumPairsQ]⟩

/-- `enumPairsL`, tail recursive (a prototype may have very many
parameters). -/
partial def enumPairsLM (S : Squash (PairMemo enumPairsC)) (acc : EnumPairs) :
    (l l' : List QualType) → PairRes enumPairsC (enumPairsL acc l l')
  | .mk t _ _ :: as, .mk t' _ _ :: bs =>
    let r := enumPairsCM S t t'
    let rs := enumPairsLM r.1.1 (mergeNew acc r.1.2) as bs
    ⟨rs.1, by rw [rs.2, r.2]; simp only [enumPairsL]⟩
  | [], l' => ⟨(S, acc), by simp [enumPairsL]⟩
  | l@(_ :: _), [] => ⟨(S, acc), by cases l <;> simp [enumPairsL]⟩
end

/-- The pairs of enum entries of two units' declarations of one entity that
occupy the same positions of its type (`enumPairsC`). -/
def enumPairs (a b : CType) : Array (Nat × Nat) := (enumPairsCM default a b).1.2.1

/-- The linked composite and enum tables: per unit, the linked entry of
each of its entries, and the linked entries with the unit and entry each
is copied from (see the module documentation). -/
def linkTables (units : Array Program) :
    Except String (Array (Array Nat) × Array (Array Nat) × Array (Nat × Nat) × Array (Nat × Nat) ×
      Std.HashMap Nat (Array Nat) × Std.HashMap Nat (Array Nat)) := do
  -- Composites. Entry 0 is the `va_list` structure of every unit.
  let mut cslots : Array (Array Slot) := #[]
  let mut csrc : Array (Nat × Nat) := #[(0, 0)]
  let mut byKey : Std.HashMap String (Array Nat) := {}
  -- The units' definitions that share each entry, as (unit, entry).
  let mut sharers : Std.HashMap Nat (Array (Nat × Nat)) := {}
  -- The entries compatible with each complete entry, of definitions of
  -- other units (`Composite.linkedCompatible`).
  let mut compat : Std.HashMap Nat (Array Nat) := {}
  let mut esrc : Array (Nat × Nat) := #[]
  let mut eslots : Array (Array Slot) := #[]
  let mut ebyKey : Std.HashMap String (Array Nat) := {}
  for h : u in [0:units.size] do
    let p := units[u]
    -- The caches of the checks of this unit's composites against earlier
    -- units' (every check is of a pair `(v, u)`): dropped after the unit,
    -- whose caches no later check reads, so that the link keeps the memos
    -- of one unit at a time.
    let mut memo : CompatMemo := {}
    let mut slots : Array Slot := #[.shared 0]
    let mut claimed : Std.HashSet Nat := {}
    let mut newKeys : Array (String × Nat) := #[]
    -- This unit's complete definitions by key (`linkKey`): two of one key
    -- (untagged, or of prototype scope) are two types of the unit.
    let mut ownByKey : Std.HashMap String (Array Nat) := {}
    for h : i in [1:p.composites.size] do
      let c := p.composites[i]
      if c.complete && !c.inFunction then
        let k := linkKey p i
        ownByKey := ownByKey.insert k (((ownByKey[k]?).getD #[]).push i)
    for h : i in [1:p.composites.size] do
      let c := p.composites[i]!
      if !c.complete && c.tag.isSome && !c.inFunction then slots := slots.push .pending; continue
      let key := linkKey p i
      -- The first unclaimed entry of the same key whose definitions are
      -- identical to this one (`strict`, compared with the entry's first),
      -- unless an entry compatible with it has a definition of this unit
      -- (two types of one unit, which are not compatible with each other).
      -- Nor when two types of one unit would then be compatible through
      -- other units' definitions: another definition of this unit is
      -- compatible with the entry, or this one with another entry of a unit
      -- that has a definition sharing the entry. All are then entries of
      -- their own, each compatible with the others' (two of one unit
      -- excepted).
      let mut reuse := none
      let cands := if !c.inFunction && c.complete then (byKey[key]?).getD #[] else #[]
      let rivals := ((ownByKey[key]?).getD #[]).filter (· != i)
      for g in cands do
        if claimed.contains g || ((compat[g]?).getD #[]).any claimed.contains then continue
        let ds := (sharers[g]?).getD #[]
        let some (v₀, j₀) := ds[0]? | continue
        let (same, m) := crossCompatMemo true units memo v₀ j₀ u i
        memo := m
        if !same then continue
        let mut contested := false
        for i' in rivals do
          let (r, m) := crossCompatMemo false units memo v₀ j₀ u i'
          memo := m
          if r then contested := true; break
        if !contested && cands.size > 1 then
          for h in cands do
            if h == g || !((sharers[h]?).getD #[]).any (fun (v, _) => ds.any (·.1 == v)) then continue
            let some (v₁, j₁) := ((sharers[h]?).getD #[])[0]? | continue
            let (r, m) := crossCompatMemo false units memo v₁ j₁ u i
            memo := m
            if r then contested := true; break
        if !contested then reuse := some g; break
      match reuse with
      | some g =>
        claimed := claimed.insert g; slots := slots.push (.shared g)
        sharers := sharers.insert g (((sharers[g]?).getD #[]).push (u, i))
      | none =>
        let g := csrc.size
        csrc := csrc.push (u, i)
        -- (Claimed too: an entry of this unit, for the check above.)
        slots := slots.push (.fresh g); claimed := claimed.insert g
        sharers := sharers.insert g #[(u, i)]
        if c.complete && !c.inFunction then newKeys := newKeys.push (key, g)
        -- The entries of other units' definitions compatible with this one
        -- though not identical (`Composite.linkedCompatible`; compared with
        -- each entry's first definition, identical to the others), in both
        -- directions: not those that have a definition of this unit.
        for g' in cands do
          if claimed.contains g' then continue
          let some (v₀, j₀) := ((sharers[g']?).getD #[])[0]? | continue
          let (ok, m) := crossCompatMemo false units memo v₀ j₀ u i
          memo := m
          if ok then
            compat := compat.insert g (((compat[g]?).getD #[]).push g')
            compat := compat.insert g' (((compat[g']?).getD #[]).push g)
    -- A unit's own entries become candidates for later units only.
    for (k, g) in newKeys do byKey := byKey.insert k (((byKey[k]?).getD #[]).push g)
    cslots := cslots.push slots
    let mut es : Array Slot := #[]
    let mut eclaimed : Std.HashSet Nat := {}
    let mut enew : Array (String × Nat) := #[]
    for h : i in [0:p.enums.size] do
      let e := p.enums[i]
      if enumForward e then es := es.push .pending; continue
      let key := enumKey e
      match ((ebyKey[key]?).getD #[]).find? (!eclaimed.contains ·) with
      | some g => eclaimed := eclaimed.insert g; es := es.push (.shared g)
      | none =>
        let g := esrc.size
        esrc := esrc.push (u, i)
        es := es.push (.fresh g)
        enew := enew.push (key, g)
    for (k, g) in enew do ebyKey := ebyKey.insert k (((ebyKey[k]?).getD #[]).push g)
    eslots := eslots.push es
  -- Forward declarations: the definition of the same tag, when there is
  -- only one; otherwise, for an enum, the one the linked declarations
  -- connect them to (an external object or function declared in both
  -- units, whose types have the forward declaration and a definition at the
  -- same position).
  let tagOfC (g : Nat) : Option String := do
    let (u, i) ← csrc[g]?
    let c ← units[u]? >>= (·.composites[i]?)
    let t ← c.tag
    if c.complete && !c.inFunction then some s!"{c.isUnion} {t}" else none
  let tagOfE (g : Nat) : Option String := do
    let (u, i) ← esrc[g]?
    let e ← units[u]? >>= (·.enums[i]?)
    e.tag
  let pendTagC (u i : Nat) : Option String := do
    let c ← units[u]? >>= (·.composites[i]?)
    let t ← c.tag
    some s!"{c.isUnion} {t}"
  let pendTagE (u i : Nat) : Option String := do
    let e ← units[u]? >>= (·.enums[i]?)
    e.tag
  let mut candC : Std.HashMap String (Array Nat) := {}
  for g in [0:csrc.size] do
    if let some t := tagOfC g then candC := candC.insert t (((candC[t]?).getD #[]).push g)
  let mut candE : Std.HashMap String (Array Nat) := {}
  for g in [0:esrc.size] do
    if let some t := tagOfE g then candE := candE.insert t (((candE[t]?).getD #[]).push g)
  -- The units that provide each complete entry (the one it is copied from,
  -- and those whose equal definitions share it).
  let mut providers : Std.HashMap Nat (Std.HashSet Nat) := {}
  for h : u in [0:units.size] do
    for h' : i in [0:units[u].composites.size] do
      let c := units[u].composites[i]
      if c.complete && !c.inFunction && c.tag.isSome then
        if let some g := cslots[u]![i]!.id? then
          providers := providers.insert g (((providers[g]?).getD {}).insert u)
  -- A structure or union forward declaration: the completions of its tag in
  -- other units (C11 6.2.7p1, across units; a unit's own completion is
  -- another type, as a tag of prototype scope is). With one, it is bound
  -- to it; with several, it is an entry compatible with each
  -- (`Composite.linkedForward`), shared by the forward declarations that
  -- have the same ones, below; with none, an entry shared by the others.
  let otherCompletions (u : Nat) (t : String) : Array Nat :=
    ((candC[t]?).getD #[]).filter fun g => ((providers[g]?).getD {}).toList.any (· != u)
  for u in [0:units.size] do
    for i in [0:cslots[u]!.size] do
      if cslots[u]![i]! == .pending then
        if let some t := pendTagC u i then
          if let #[g] := otherCompletions u t then cslots := cslots.modify u (·.set! i (.shared g))
    for i in [0:eslots[u]!.size] do
      if eslots[u]![i]! == .pending then
        if let some t := pendTagE u i then
          if let some #[g] := candE[t]? then eslots := eslots.modify u (·.set! i (.shared g))
  -- The declarations of each external symbol, by unit.
  let mut decls : Std.HashMap String (Array (Nat × CType)) := {}
  for h : u in [0:units.size] do
    let p := units[u]
    for g in p.globals do
      if g.linkage == .external then decls := decls.insert g.symbol (((decls[g.symbol]?).getD #[]).push (u, g.type.ty))
    for f in p.functions do
      if f.linkage == .external then
        decls := decls.insert f.symbol (((decls[f.symbol]?).getD #[]).push (u, .function f.type))
  let mut changed := true
  while changed do
    changed := false
    for (_, ds) in decls.toList do
      for (u, a) in ds do
        for (v, b) in ds do
          if u == v then continue
          for (i, j) in enumPairs a b do
            match eslots[u]![i]?, eslots[v]![j]? with
            | some .pending, some s =>
              if let some g := s.id? then
                if tagOfE g == pendTagE u i && (tagOfE g).isSome then
                  eslots := eslots.modify u (·.set! i (.shared g)); changed := true
            | _, _ => pure ()
  -- What remains: one shared incomplete entry per tag and set of the
  -- completions it is compatible with (`Composite.linkedForward`: those of
  -- other units, when there are several), whatever the order.
  let mut fwdC : Std.HashMap String Nat := {}
  let mut fwdE : Std.HashMap String Nat := {}
  let mut several : Std.HashMap Nat (Array Nat) := {}
  for u in [0:units.size] do
    for i in [0:cslots[u]!.size] do
      if cslots[u]![i]! == .pending then
        let t := (pendTagC u i).getD ""
        let others := otherCompletions u t
        let others := if others.size ≥ 2 then others.qsort (· < ·) else #[]
        let key := s!"{t}|{others}"
        match fwdC[key]? with
        | some g => cslots := cslots.modify u (·.set! i (.shared g))
        | none =>
          let g := csrc.size
          csrc := csrc.push (u, i); fwdC := fwdC.insert key g
          if !others.isEmpty then several := several.insert g others
          cslots := cslots.modify u (·.set! i (.fresh g))
    for i in [0:eslots[u]!.size] do
      if eslots[u]![i]! == .pending then
        let t := (pendTagE u i).getD ""
        match fwdE[t]? with
        | some g => eslots := eslots.modify u (·.set! i (.shared g))
        | none =>
          let g := esrc.size
          esrc := esrc.push (u, i); fwdE := fwdE.insert t g
          eslots := eslots.modify u (·.set! i (.fresh g))
  let cmaps := cslots.map (·.map fun s => s.id?.getD 0)
  let emaps := eslots.map (·.map fun s => s.id?.getD 0)
  return (cmaps, emaps, csrc, esrc, several, compat)

/-! ## The link check of the uses (C11 6.9p5) -/

/-- The symbols the AST of `p` refers to: the global references of its
function bodies (inline definitions of other names included) and the
addresses of its flattened initialisers. -/
def astRefs (p : Program) : Std.HashSet String := Id.run do
  let ofE (acc : Std.HashSet String) (e : Expr) : Std.HashSet String :=
    match e.node with
    | .var (.global s _) => acc.insert s
    | _ => acc
  let mut acc : Std.HashSet String := {}
  for f in p.functions ++ p.sharedFunctions do
    if let some b := f.body then acc := foldS ofE (fun a _ => a) acc b.body
  for g in p.globals do
    if let some gi := g.init then
      for it in gi.flat do
        if let .addr s _ := it then acc := acc.insert s
  return acc

/-- Whether a declaration is the C library's, as the program sees it: one
written in system-header context (`DeclProvenance.system`), or one the
frontend made itself, which no declaration of the program wrote (a
function a builtin calls). -/
def systemDeclared (ds : Array DeclLoc) : Bool :=
  ds.isEmpty || ds.any fun d => d.provenance.any (·.system)

/-- The symbols that a unit uses (`Program.usedExternals`) and that the
link leaves undefined with nothing to resolve them: no unit defines the
symbol (strongly or weakly; an inline definition is not an external one,
C11 6.7.4p7), and the using unit defines nothing of that symbol (a use
through an assembler name, `extern int v __asm__("actual")`, of the unit's
`static int actual`); the linked program's AST does not refer to it
(`refs`, the `astRefs` of the program as linked, the overridden weak
definitions gone and the internal symbols renamed: the linker and the run
see those references, as an object file has them, and resolve them against
the C library); it is not a weak symbol (which may stay undefined; the
weakness of the symbol's own entry, `Program.globals` and
`Program.functions`, not of another spelling of it); no unit declares it in
system-header context (`systemDeclared`: the C library's); and it is not a
name of the C standard library (`libraryNames`: a program may declare a
library function without its header, C11 7.1.4p2, and the implementation
defines it). These are the uses that constant folding and the operands
typed but not evaluated removed from the AST (`extern int missing; int x =
0 && &missing;`): C11 6.9p5 requires a definition all the same, which GCC
does not check, as its output has no reference left. In order of the
units, then of the symbols. -/
def undefinedUses (units : Array Program) (refs : Std.HashSet String) : Array String := Id.run do
  let mut provided : Std.HashSet String := {}
  for p in units do
    for g in p.globals do
      if g.linkage == .external && (g.status != .declaration || g.common || g.attrs.weak ||
          systemDeclared g.declLocs) then
        provided := provided.insert g.symbol
    for g in p.sharedGlobals do
      if g.linkage == .external && (g.status != .declaration || g.common || systemDeclared g.declLocs) then
        provided := provided.insert g.symbol
    for f in p.functions do
      if f.linkage == .external && (strongFunction f || f.attrs.weak || systemDeclared f.declLocs) then
        provided := provided.insert f.symbol
    for f in p.sharedFunctions do
      if f.linkage == .external && (strongFunction f || systemDeclared f.declLocs) then
        provided := provided.insert f.symbol
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for p in units do
    if p.usedExternals.all (fun s => provided.contains s || libraryNames.contains s) then continue
    -- What the unit defines itself, with any linkage.
    let own : Std.HashSet String :=
      (p.globals.filter (·.status != .declaration)).foldl (fun acc g => acc.insert g.symbol)
        ((p.functions.filter fun f => f.body.isSome && (f.linkage != .external || strongFunction f)).foldl (fun acc f => acc.insert f.symbol) {})
    for s in p.usedExternals do
      if provided.contains s || libraryNames.contains s || own.contains s || refs.contains s ||
          seen.contains s then continue
      seen := seen.insert s; out := out.push s
  return out

/-- The error for the first undefined use (`undefinedUses`), if any. -/
def checkUsesWith (units : Array Program) (refs : Std.HashSet String) : Except String Unit :=
  match (undefinedUses units refs)[0]? with
  | some s => throw s!"undefined reference to '{s}': it is used (C11 6.9p5) but defined nowhere \
      (the AST keeps no reference to it, as GCC's output keeps none, and GCC links the program)"
  | none => pure ()

/-- A definition the linker sees, of an object or a function. -/
structure Def where
  unit : Nat
  weak : Bool

/-- The linked table `cs` with the compatible definitions of each complete
entry (`Composite.linkedCompatible`) narrowed to those its relation keeps:
of each pair, both list the other, and their members are compatible as
the table relates the composites they reach (`linkedPairError?`, with the
enums `es`), until no pair is dropped (the greatest such relation). The
pairs `crossCompat` found are kept (the entries of the composites it
compared are one or a pair it found too); this makes the table's relation
the one the JSON decoder checks, whatever the units. -/
partial def pruneLinkedCompatible (es : Array EnumInfo) (cs : Array Composite) : Array Composite := Id.run do
  -- One memo for each relation (the table's, which an iteration narrows).
  let mut S : Squash (LinkedCompatMemo es (linkedRel cs)) := default
  let mut cs' := cs
  let mut dropped := false
  for h : i in [0:cs.size] do
    let c := cs[i]
    if c.linkedCompatible.isEmpty then continue
    let mut keep : Array Nat := #[]
    for j in c.linkedCompatible do
      let ok ← match cs[j]? with
        | some d =>
          if j == i || !d.linkedCompatible.contains i then pure false
          else
            let (w, S') := linkedPairError? es (linkedRel cs) S c d
            S := S'; pure w.isNone
        | none => pure false
      if ok then keep := keep.push j else dropped := true
    cs' := cs'.set! i { c with linkedCompatible := keep }
  return if dropped then pruneLinkedCompatible es cs' else cs

/-- Link the elaborated units of one program (see the module documentation). -/
def link (units : Array Program) : Except String Program := do
  let some first := units[0]? | throw "no translation units"
  for h : u in [0:units.size] do
    if units[u].target != first.target then
      throw s!"unit {u} is for target {units[u].target}, unit 0 for {first.target}"
  let (cmaps, emaps, csrc, esrc, several, compat) ← linkTables units
  -- Each unit's own names: internal (or no) linkage, and string literals.
  -- (The sets first, each built once: built in the function of each unit,
  -- the compiler built its set again at each name renamed, quadratic in
  -- the globals, issue #645.)
  let owns : Array (Std.HashSet String) := units.map fun p =>
    (p.globals.filter (·.linkage != .external)).foldl (fun s g => s.insert g.symbol)
      ((p.functions.filter (·.linkage == .internal)).foldl (fun s f => s.insert f.symbol)
        (p.strings.foldl (fun s sd => s.insert sd.symbol) {}))
  let syms : Array (String → String) := (List.range units.size).toArray.map fun u =>
    fun s => if units.size > 1 && (owns[u]?.getD {}).contains s then s!"{s}@{u}" else s
  -- An atomic type of a composite one unit leaves incomplete gets its
  -- layout from the unit that completes it.
  let layouts : Array (Option (Nat × Nat)) := csrc.map fun (u, i) =>
    compositeLayouts units[u]!.composites i
  -- Each unit's renumbering, with the renumbered function types of its
  -- declarations (`Remap.warm`), so that the linked program's types share
  -- their nodes as the unit's do.
  let remaps : Array Remap := (List.range units.size).toArray.map fun u =>
    let p := units[u]!
    let shared : Std.HashSet String :=
      (p.sharedGlobals.map (·.symbol) ++ p.sharedFunctions.map (·.symbol)).foldl (·.insert ·) {}
    let owners : Std.HashMap String (Bool × QualType) :=
      if shared.isEmpty then {} else
      let m := p.globals.foldl (fun m g =>
        if shared.contains g.symbol then m.insert g.symbol (false, g.type) else m) {}
      p.functions.foldl (fun m f =>
        if shared.contains f.symbol then m.insert f.symbol (true, .ofType (.function f.type)) else m) m
    let r : Remap :=
      { comp := cmaps[u]!, enum := emaps[u]!, sym := syms[u]!, atomicLayout := fun id => (layouts[id]?).join,
        owners }
    let locals (f : FunctionDecl) : Array QualType :=
      match f.body with
      | some b => b.params.map (·.var.type) ++ b.params.map (·.incoming) ++ b.locals.map (·.type)
      | none => #[]
    r.warm (p.typedefs.map (·.2) ++ p.composites.flatMap (·.members.map (·.type)) ++
        (p.globals ++ p.sharedGlobals).map (·.type) ++ (p.functions ++ p.sharedFunctions).flatMap locals)
      ((p.functions ++ p.sharedFunctions).map (·.type))
  let remap (u : Nat) : Remap := remaps[u]!
  -- A union is transparent when it is in any unit.
  -- A structure or union `may_alias` in one unit and defined without it in
  -- another is not supported: the linked entry is one, and an access
  -- through it in the unit without the attribute is not exempt (#480).
  let mut transparent : Std.HashSet Nat := {}
  let mut mayAlias : Std.HashSet Nat := {}
  let mut plain : Std.HashSet Nat := {}
  for h : u in [0:units.size] do
    for h : i in [0:units[u].composites.size] do
      let c := units[u].composites[i]
      if c.transparentUnion then
        if let some g := cmaps[u]![i]? then transparent := transparent.insert g
      if let some g := cmaps[u]![i]? then
        if c.mayAlias then mayAlias := mayAlias.insert g
        else if c.complete then plain := plain.insert g
  for g in mayAlias do
    if plain.contains g then
      let tag := (csrc[g]?.bind fun (u, i) => (units[u]!.composites[i]!.tag)).getD "<anonymous>"
      throw s!"the structure or union '{tag}' is 'may_alias' in one unit and not in another (not supported)"
  let comps : Array Composite := (csrc.zipIdx).map fun ((u, i), g) =>
    let c := units[u]!.composites[i]!
    { c with members := c.members.map (fun m => { m with type := mapQT (remap u) m.type }),
             transparentUnion := c.transparentUnion || transparent.contains g,
             mayAlias := c.mayAlias || mayAlias.contains g,
             linkedForward := (several[g]?).getD #[],
             linkedCompatible := (((compat[g]?).getD #[]).qsort (· < ·)) }
  let enums : Array EnumInfo := esrc.map fun (u, i) => units[u]!.enums[i]!
  let comps := pruneLinkedCompatible enums comps
  let mut globals : Array (Nat × GlobalVar) := #[]
  let mut functions : Array (Nat × FunctionDecl) := #[]
  let mut strings : Array StringData := #[]
  let mut typedefs : Array (String × QualType) := #[]
  let mut fileAsms : Array FileAsm := #[]
  let mut pragmas : Array Pragma := #[]
  -- The embedder builtins of every unit, each once; a name the units
  -- declare differently is an error.
  let mut builtins : Array BuiltinDecl := #[]
  for h : u in [0:units.size] do
    for d in units[u].builtins do
      match builtins.find? (·.name == d.name) with
      | none => builtins := builtins.push d
      | some d' => if d' != d then throw s!"the units declare the builtin '{d.name}' differently"
  for h : u in [0:units.size] do
    let p := units[u]
    let r := remap u
    globals := globals ++ p.globals.map fun g => (u, mapGlobal r g)
    -- A `static` function named `main` is not the program's entry point.
    functions := functions ++ p.functions.map fun f =>
      let f := mapFunction r f
      (u, if f.linkage == .internal && f.name == "main" then { f with name := s!"main@{u}" } else f)
    strings := strings ++ p.strings.map fun sd => { sd with symbol := r.sym sd.symbol }
    typedefs := typedefs ++ p.typedefs.map fun (n, q) => (n, mapQT r q)
    fileAsms := fileAsms ++ p.fileAsms
    pragmas := pragmas ++ p.pragmas
  -- The definitions of each external symbol, objects and functions alike
  -- (one namespace): one strong definition, or weak ones only.
  let mut defs : Std.HashMap String (Array Def) := {}
  for (u, g) in globals do
    if g.linkage == .external && g.status != .declaration && !g.common then
      defs := defs.insert g.symbol (((defs[g.symbol]?).getD #[]).push { unit := u, weak := g.attrs.weak })
  for (u, f) in functions do
    if strongFunction f then
      defs := defs.insert f.symbol (((defs[f.symbol]?).getD #[]).push { unit := u, weak := f.attrs.weak })
  let mut winner : Std.HashMap String Nat := {}
  for (sym, ds) in defs.toList do
    let strong := ds.filter (!·.weak)
    if strong.size > 1 then throw s!"multiple definition of '{sym}'"
    match strong[0]? <|> ds[0]? with
    | some d => winner := winner.insert sym d.unit
    | none => pure ()
  -- Common symbols (`GlobalVar.common`), as the ELF linker treats them: a
  -- strong definition prevails over them; otherwise they prevail over weak
  -- definitions, and are one object, the first of the largest size, with
  -- the largest alignment of them all.
  let some tgt := Target.byName? first.target | throw s!"unknown target {first.target}"
  let mut commons : Std.HashMap String (Array (Nat × GlobalVar)) := {}
  let mut commonOrder : Array String := #[]
  for (u, g) in globals do
    if g.linkage == .external && g.common then
      if !commons.contains g.symbol then commonOrder := commonOrder.push g.symbol
      commons := commons.insert g.symbol (((commons[g.symbol]?).getD #[]).push (u, g))
  let mut merged : Std.HashMap String GlobalVar := {}
  for sym in commonOrder do
    let cs := (commons[sym]?).getD #[]
    if ((defs[sym]?).getD #[]).any (!·.weak) then continue
    -- `globals` has the linked program's composite and enum numbers.
    let size (ug : Nat × GlobalVar) : Nat :=
      (Check.sizeOfTy tgt { first with composites := comps, enums := enums } ug.2.type.ty).getD 0
    let some first := cs[0]? | continue
    let best := cs.foldl (fun b c => if size c > size b then c else b) first
    let align := cs.foldl (fun a c => max a c.2.align) 0
    let explicitAlign := cs.foldl (fun a c => match a, c.2.explicitAlign with
      | some x, some y => some (max x y)
      | x, y => x <|> y) none
    winner := winner.insert sym best.1
    defs := defs.insert sym (((defs[sym]?).getD #[]).push { unit := best.1, weak := false })
    merged := merged.insert sym { best.2 with align, explicitAlign }
  -- A GNU alias denotes the definition of its own unit: a weak definition
  -- that another unit's overrides is kept, under its unit's name, for the
  -- aliases of its unit.
  let mut aliasTargets : Std.HashSet (Nat × String) := {}
  for (u, g) in globals do
    if let some t := g.attrs.aliasOf then aliasTargets := aliasTargets.insert (u, t)
  for (u, f) in functions do
    if let some t := f.attrs.aliasOf then aliasTargets := aliasTargets.insert (u, t)
  let overridden (u : Nat) (sym : String) : Bool := (winner[sym]?).any (· != u)
  -- A label address denotes a label of its own unit's definition too: a
  -- weak definition whose labels a static of its unit takes is kept in
  -- the same way, and the label addresses of the unit name it.
  for (u, g) in globals do
    if let some gi := g.init then
      for f in gi.typed.labelFunctions #[] do aliasTargets := aliasTargets.insert (u, f)
      for it in gi.flat do
        if let .labelAddr f _ := it then aliasTargets := aliasTargets.insert (u, f)
  let kept (u : Nat) (f : String) : Bool := overridden u f && (defs[f]?).any (·.any (·.unit == u))
  let labelRemap (u : Nat) : Remap :=
    { comp := #[], enum := #[], sym := id,
      rewrite := some fun
        | .mk (.labelAddr f l) t c loc => if kept u f then some (.mk (.labelAddr s!"{f}@{u}" l) t c loc) else none
        | _ => none }
  let relabelGlobal (u : Nat) (g : GlobalVar) : GlobalVar :=
    if !(g.init.any fun gi => !(gi.typed.labelFunctions #[]).isEmpty ||
          gi.flat.any fun | .labelAddr .. => true | _ => false) then g
    else { g with init := g.init.map fun gi =>
      { gi with typed := mapSI (labelRemap u) gi.typed,
                flat := gi.flat.map fun
                  | .labelAddr f l => if kept u f then .labelAddr s!"{f}@{u}" l else .labelAddr f l
                  | it => it } }
  let relabelBody (u : Nat) (f : FunctionDecl) : FunctionDecl :=
    { f with body := f.body.map fun b => { b with body := mapS (labelRemap u) b.body } }
  let retarget (u : Nat) (a : SymbolAttrs) : SymbolAttrs :=
    match a.aliasOf with
    | some t => if overridden u t && (defs[t]?).any (·.any (·.unit == u)) then { a with aliasOf := some s!"{t}@{u}" } else a
    | none => a
  let mut gs : Array GlobalVar := #[]
  let mut declared : Std.HashSet String := {}
  for (u, g) in globals do
    let g := relabelGlobal u { g with attrs := retarget u g.attrs }
    if g.linkage != .external then gs := gs.push g; continue
    if g.common then
      if winner[g.symbol]? == some u then
        if let some m := merged[g.symbol]? then gs := gs.push m
      continue
    if g.status == .declaration then
      if !defs.contains g.symbol && !declared.contains g.symbol then
        declared := declared.insert g.symbol; gs := gs.push g
      continue
    if winner[g.symbol]? == some u then gs := gs.push g
    else if aliasTargets.contains (u, g.symbol) then
      gs := gs.push { g with symbol := s!"{g.symbol}@{u}", linkage := .internal }
  let mut fs : Array FunctionDecl := #[]
  let mut fdeclared : Std.HashSet String := {}
  for (u, f) in functions do
    let f := { f with attrs := retarget u f.attrs }
    if f.linkage == .internal then fs := fs.push f; continue
    if strongFunction f then
      if winner[f.symbol]? == some u then fs := fs.push f
      else if aliasTargets.contains (u, f.symbol) then
        fs := fs.push { relabelBody u f with symbol := s!"{f.symbol}@{u}", linkage := .internal, definition := .internal }
      continue
    -- Declarations and inline definitions: only when no unit defines the
    -- symbol, one entry each, an inline definition first.
    if defs.contains f.symbol then continue
    if f.body.isSome then
      if !fs.any (fun x => x.linkage == .external && x.symbol == f.symbol && x.body.isSome) then
        fs := (fs.filter fun x => !(x.linkage == .external && x.symbol == f.symbol)).push f
        fdeclared := fdeclared.insert f.symbol
    else if !fdeclared.contains f.symbol then
      fdeclared := fdeclared.insert f.symbol; fs := fs.push f
  -- The uses of every unit, each once, sorted.
  let used := units.foldl (fun acc p => p.usedExternals.foldl (·.insert ·) acc) ({} : Std.HashSet String)
  let linked : Program :=
    { target := first.target, composites := comps, enums, globals := gs, functions := fs,
      strings, typedefs, fileAsms, builtins, pragmas, usedExternals := used.toArray.qsort (· < ·),
      -- A program of one unit keeps its order (`Program.sections`); one
      -- of several has none, its positions coming from several units.
      sections := if units.size == 1 then first.sections else #[] }
  -- The link check of the uses, against the references that survive the
  -- choice of the definitions.
  checkUsesWith units (astRefs linked)
  return linked

/-- The link check of the uses (C11 6.9p5; `undefinedUses`): of one unit,
against its own references; of several, as `link` makes it. -/
def checkUses (units : Array Program) : Except String Unit :=
  if units.size ≤ 1 then checkUsesWith units ((units[0]?.map astRefs).getD {})
  else (link units).map fun _ => ()

end LeanCFrontend.Link
