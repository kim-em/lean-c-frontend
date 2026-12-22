/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.TypeMemo
import LeanCFrontend.Ast.Expr
import Std.Data.HashMap

/-!
# Generated type names for the printers

`--emit=c` and `--emit=decls` print types from their structure. The
elaborator shares the components of types, so a type may be exponentially
larger as a tree than in memory (a chain of typedefs, each a pointer to a
function taking and returning the one before, issue #258), and printed in
full its text would be too. Both printers instead print a type of more
than `limit` nodes as a tree by a generated name, defined once from its
components (`docs/AST.md`, *Generated type names*):

- a type is named when its tree has more than `limit` nodes (`big`) and,
  for `--emit=c`, it has no variable length array that a file-scope
  typedef cannot spell (`Info.vmScoped`: a `[n]` bound, which depends on
  the block it is printed in, or a `[*]` outside the parameter types of
  its function types; such a type is printed in full, and its components
  that have none by name). A `[*]` in a parameter type (the erased bound
  of a variably modified parameter, `void (*)(int (*)[*])`) is in
  prototype scope, where a typedef may spell it (#445). A
  type of at most `limit` nodes is never named, nor is anything in it, so
  the output for every program without larger types is what it was before
  names were generated;
- two types get the same name exactly when they print the same (`peC`),
  without the typedef names the types were written with or the alignments
  of aligned typedefs, with the qualifiers of an array on its elements (as
  both printers print them), and, for `--emit=decls`, variable length
  array bounds as `*`. A 128-bit hash of what is printed (`Info.h1`,
  `Info.h2`, `Info.classHex`) finds the candidates, and the printers check
  each (`samePrint`) before giving its name.

`infoC` is the specification, by structural recursion (exponential on such
types). `query` computes it through a memo of the nodes it has met, keyed
by their address in memory (`withPtrAddr`) and the qualifiers they are
met with, with an explicit stack, as `TypeMemo.walk` does, so that a type
as deep as a long chain of pointers does not use the native stack. The
memo is a `Squash` of a memo whose entries are correct, so that `query`'s
result does not depend on the addresses (`query_eq`). `samePrint` decides
`peC` in the same way, through a memo of pairs of nodes, so that two
equal types built separately are compared in time linear in their size in
memory.
-/

namespace LeanCFrontend.Emit.TypeNames

open LeanCFrontend.Ast

/-- A type whose tree has more than this many nodes is printed by name
(`Info.named`). -/
def limit : Nat := 256

mutual
/-- `n` minus the number of nodes of the tree of a type, or `0` when it has
`n` or more: a bounded amount of work (`JsonCodec.fuelC`). A type for
which `fuelC t (limit + 1)` is not zero is never named, nor is anything in
it. -/
def fuelC : CType → Nat → Nat
  | _, 0 => 0
  | .pointer p, n + 1 | .array p _, n + 1 => fuelQ p n
  | .atomic b _ _, n + 1 => fuelC b n
  | .function (.mk r ps _ _), n + 1 => fuelL ps (fuelQ r n)
  | _, n + 1 => n
termination_by structural t => t
def fuelQ : QualType → Nat → Nat
  | .mk t _ _, n => fuelC t n
termination_by structural q => q
def fuelL : List QualType → Nat → Nat
  | _, 0 => 0
  | [], n => n
  | p :: ps, n => fuelL ps (fuelQ p n)
termination_by structural l => l
end

/-- Whether a type has more than `limit` nodes as a tree. -/
@[inline] def big (t : CType) : Bool := fuelC t (limit + 1) == 0

/-- What is known of a type, as one of the printers prints it. -/
structure Info where
  /-- The number of nodes of its tree, at most `limit + 1`. -/
  tree : Nat
  /-- Whether it has a variable length array (`[n]` or `[*]`) anywhere,
  parameter types included. -/
  vm : Bool
  /-- Whether it has a variable length array that a file-scope typedef
  cannot spell: a `[n]` anywhere, or a `[*]` outside the parameter types
  of its function types (where it is in prototype scope, C11 6.7.6.2p4,
  as in `void (*)(int (*)[*])`, the type of a pointer to a function with
  a variably modified parameter, #445). -/
  vmScoped : Bool
  /-- Whether it has a `[n]` bound anywhere. -/
  vmVar : Bool
  /-- Whether it mentions `_Atomic` anywhere, parameter types included. -/
  atomic : Bool
  /-- Its class: a 128-bit hash of what the printer prints. -/
  h1 : UInt64
  h2 : UInt64
  deriving Inhabited

/-- Whether a type is printed by name: `normal` for `--emit=decls`, where
variable length arrays print as `[*]` and so may be named too. -/
@[inline] def Info.named (normal : Bool) (i : Info) : Bool :=
  i.tree > limit && (normal || !i.vmScoped)

/-- A node with the key `k1`, `k2` and the components `kids`: for a
function type (`fnHere`), its return type, then its parameter types. -/
def node (k1 k2 : UInt64) (vmHere varHere fnHere atHere : Bool) (kids : List Info) : Info :=
  { tree := min (limit + 1) (kids.foldl (fun a i => a + i.tree) 1)
    vm := vmHere || kids.any (·.vm)
    vmScoped := vmHere ||
      if fnHere then kids.head?.any (·.vmScoped) || kids.any (·.vmVar) else kids.any (·.vmScoped)
    vmVar := varHere || kids.any (·.vmVar)
    atomic := atHere || kids.any (·.atomic)
    h1 := kids.foldl (fun h i => mixHash h i.h1) (mixHash k1 (UInt64.ofNat kids.length))
    h2 := kids.foldl (fun h i => mixHash (mixHash h 0x2545F4914F6CDD1D) i.h2) (mixHash k2 0x5851F42D4C957F2D) }

/-- The C qualifiers and `mayAlias` as bits. -/
@[inline] def qbits (q : Quals) : UInt64 :=
  (if q.const then 1 else 0) + (if q.volatile then 2 else 0) + (if q.restrict then 4 else 0) +
    (if q.mayAlias then 8 else 0)

/-- The qualifiers a component is printed with: its own, and those of the
array it is the element of (`extra`). -/
@[inline] def qv (q extra : Quals) : Quals := (q.union extra).printed

/-- What a type is printed for: `--emit=c`; `--emit=decls`, which prints
every variable length array bound as `*`; and `--emit=decls`'s sorting keys (`Emit.Normal.shallowKey`), which are
`decls` without the numbers of the composites and enums (those of the
program's tables, which elaborating `--emit=c`'s output may renumber). -/
inductive Mode where
  | c | decls | key
  deriving DecidableEq, Inhabited

/-- Whether variable length array bounds print as `*`. -/
@[inline] def Mode.normal : Mode → Bool
  | .c => false
  | _ => true

/-- The key of a node, without its components: what the printer prints at
it. `--emit=c` (`m` false) prints variable length array bounds by name,
`--emit=decls` every one as `*`. Both print the qualifiers of a function
type (`--emit=c` as those of a `__typeof__` of the unqualified type,
#384). -/
def nodeKey (m : Mode) : CType → Quals → UInt64
  | .void, q => mixHash 1 (qbits q)
  | .int k, q => mixHash (mixHash 2 (hash k)) (qbits q)
  | .enum i, q => mixHash (mixHash 3 (if m = .key then 0 else hash i)) (qbits q)
  | .float k, q => mixHash (mixHash 4 (hash k)) (qbits q)
  | .complex k, q => mixHash (mixHash 5 (hash k)) (qbits q)
  | .pointer _, q => mixHash 6 (qbits q)
  | .array _ n, _ =>
    mixHash 7 (match n with
      | .fixed k => mixHash 1 (hash k)
      | .incomplete => 2
      | .variable b => if m.normal then 3 else mixHash 4 (hash b)
      | .unspecified => 3)
  | .function (.mk _ _ v p), q =>
    mixHash (mixHash (mixHash 8 (hash v)) (hash p)) (qbits q)
  | .composite i, q => mixHash (mixHash 9 (if m = .key then 0 else hash i)) (qbits q)
  | .nullptr, q => mixHash 10 (qbits q)
  | .atomic _ s a, q => mixHash (mixHash (mixHash 11 (hash s)) (hash a)) (qbits q)

/-- Whether a node is a variable length array. -/
def vmHere : CType → Bool
  | .array _ (.variable _) | .array _ .unspecified => true
  | _ => false

/-- Whether a node is an array with a `[n]` bound. -/
def varHere : CType → Bool
  | .array _ (.variable _) => true
  | _ => false

/-- Whether a node is a function type. -/
def fnHere : CType → Bool
  | .function _ => true
  | _ => false

/-- Whether a node is an atomic type. -/
def atHere : CType → Bool
  | .atomic .. => true
  | _ => false

/-- The components of a node, with the qualifiers each is printed with. -/
def kids : CType → Quals → List (CType × Quals)
  | .pointer (.mk t q _), _ => [(t, qv q {})]
  | .array (.mk t q _) _, qs => [(t, qv q qs)]
  | .function (.mk (.mk rt rq _) ps _ _), _ => (rt, qv rq {}) :: ps.map fun p => (p.ty, qv p.quals {})
  | .atomic b _ _, _ => [(b, {})]
  | _, _ => []

mutual
/-- The specification: a type met with the qualifiers `qs` (its own, and
those of the arrays it is the element of). -/
def infoC (m : Mode) : CType → Quals → Info
  | .pointer p, qs => node (nodeKey m (.pointer p) qs) (nodeKey m (.pointer p) qs * 31) false false false false
      [infoQ m p {}]
  | .array e n, qs => node (nodeKey m (.array e n) qs) (nodeKey m (.array e n) qs * 31)
      (vmHere (.array e n)) (varHere (.array e n)) false false [infoQ m e qs]
  | .function f, qs => infoF m f qs
  | .atomic b s a, qs => node (nodeKey m (.atomic b s a) qs) (nodeKey m (.atomic b s a) qs * 31)
      false false false true [infoC m b {}]
  | c, qs => node (nodeKey m c qs) (nodeKey m c qs * 31) false false false false []
termination_by structural c => c
def infoQ (m : Mode) : QualType → Quals → Info
  | .mk t q _, extra => infoC m t (qv q extra)
termination_by structural q => q
def infoF (m : Mode) : FunType → Quals → Info
  | .mk r ps v p, qs =>
    node (nodeKey m (.function (.mk r ps v p)) qs) (nodeKey m (.function (.mk r ps v p)) qs * 31)
      false false true false (infoQ m r {} :: infoL m ps)
termination_by structural f => f
def infoL (m : Mode) : List QualType → List Info
  | [] => []
  | p :: ps => infoQ m p {} :: infoL m ps
termination_by structural l => l
end

theorem infoL_eq (m : Mode) : ∀ ps : List QualType,
    infoL m ps = ps.map fun p => infoC m p.ty (qv p.quals {})
  | [] => by simp [infoL]
  | .mk t q w :: ps => by simp [infoL, infoQ, infoL_eq m ps, QualType.ty, QualType.quals]

/-- A node from its components (`kids`): every node is one. -/
theorem infoC_eq (m : Mode) (c : CType) (qs : Quals) :
    infoC m c qs = node (nodeKey m c qs) (nodeKey m c qs * 31) (vmHere c) (varHere c) (fnHere c)
      (atHere c) ((kids c qs).map fun d => infoC m d.1 d.2) := by
  cases c with
  | pointer p => obtain ⟨t, q, w⟩ := p; simp [infoC, infoQ, kids, vmHere, varHere, fnHere, atHere]
  | array e n =>
    obtain ⟨t, q, w⟩ := e
    cases n <;> simp [infoC, infoQ, kids, vmHere, varHere, fnHere, atHere]
  | function f =>
    obtain ⟨⟨rt, rq, rw⟩, ps, v, p⟩ := f
    simp [infoC, infoF, infoQ, kids, vmHere, varHere, fnHere, atHere, infoL_eq, Function.comp_def]
  | atomic b s a => simp [infoC, kids, vmHere, varHere, fnHere, atHere]
  | _ => simp [infoC, kids, vmHere, varHere, fnHere, atHere]

/-! ## The memo -/

instance (x : Info) : Subsingleton { i : Info // i = x } :=
  ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ => by subst ha; subst hb; rfl⟩

instance (x : Info) : Inhabited { i : Info // i = x } := ⟨⟨x, rfl⟩⟩


/-- Nodes met and their infos, by key (their address and qualifiers: one
node per key). -/
structure Raw where
  m : Std.HashMap UInt64 (CType × Quals × Info) := {}

def Raw.get (M : Raw) (k : UInt64) (c : CType) (qs : Quals) : Option Info :=
  match M.m[k]? with
  | some e => if TypeMemo.same e.1 c && decide (e.2.1 = qs) then some e.2.2 else none
  | none => none

/-- A memo whose entries are correct. -/
def Memo (m : Mode) :=
  { M : Raw // ∀ (k : UInt64) (e : CType × Quals × Info), M.m[k]? = some e → e.2.2 = infoC m e.1 e.2.1 }

def Memo.empty (m : Mode) : Memo m := ⟨{}, fun k e he => by simp at he⟩

instance (m : Mode) : Inhabited (Squash (Memo m)) := ⟨Squash.mk (Memo.empty m)⟩

theorem Memo.get_eq {m : Mode} (M : Memo m) {k : UInt64} {c : CType} {qs : Quals} {i : Info}
    (h : M.1.get k c qs = some i) : i = infoC m c qs := by
  simp only [Raw.get] at h
  split at h
  next e he =>
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [← h, M.2 k e he, TypeMemo.same_eq hs.1, hs.2]
    next => simp at h
  next => simp at h

def Memo.set {m : Mode} (M : Memo m) (k : UInt64) (c : CType) (qs : Quals) (i : Info)
    (h : i = infoC m c qs) : Memo m :=
  ⟨⟨M.1.m.insert k (c, qs, i)⟩, fun k' e he => by
    simp only [Std.HashMap.getElem?_insert] at he
    split at he
    next =>
      simp only [Option.some.injEq] at he
      rw [← he]; exact h
    next => exact M.2 k' e he⟩

/-- The key of a node at address `u` met with the qualifiers `qs`: objects
are aligned to 8 bytes, so the low bits hold the qualifiers. -/
@[inline] def key (u : USize) (qs : Quals) : UInt64 := u.toUInt64 ^^^ qbits qs

/-- Whether a node has no components (decided directly, not recorded). -/
@[inline] def leaf : CType → Bool := TypeMemo.isLeaf

/-- `infoC`, from the memo when it has the node (and otherwise computed
directly: for the nodes without components, and as the fallback the
proofs need for the others, which the walk does not take). -/
def Memo.lookup {m : Mode} (M : Memo m) (c : CType) (qs : Quals) :
    { i : Info // i = infoC m c qs } :=
  if leaf c then ⟨_, rfl⟩
  else withPtrAddr c (fun u =>
    match h : M.1.get (key u qs) c qs with
    | some i => ⟨i, M.get_eq h⟩
    | none => ⟨_, rfl⟩)
    (fun _ _ => Subsingleton.elim _ _)

/-- What `query` returns. -/
abbrev Res (m : Mode) (c : CType) (qs : Quals) :=
  Squash (Memo m) × { i : Info // i = infoC m c qs }

/-- A step of the walk: compute a node's components, then the node. -/
inductive Item where
  | enter (c : CType) (qs : Quals)
  | exit (c : CType) (qs : Quals)

/-- `enter` each of `l` (the last on top). -/
def pushEnters : List (CType × Quals) → List Item → List Item
  | [], S => S
  | (c, qs) :: cs, S => pushEnters cs (.enter c qs :: S)

/-- The walk, with an explicit stack: at `enter`, a node in the memo is
skipped, and otherwise its components are entered before its exit; at
`exit`, its components are in the memo (or are leaves), and the node is
computed from them and added. -/
partial def walk {m : Mode} (c0 : CType) (qs0 : Quals) (M : Memo m) :
    List Item → Res m c0 qs0
  | [] => (Squash.mk M, M.lookup c0 qs0)
  | .enter d dq :: S =>
    if leaf d then walk c0 qs0 M S
    else withPtrAddr d (fun u =>
      if (M.1.get (key u dq) d dq).isSome then walk c0 qs0 M S
      else walk c0 qs0 M (pushEnters (kids d dq) (.exit d dq :: S)))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit d dq :: S =>
    let ks := (kids d dq).map fun x => (M.lookup x.1 x.2).1
    have hks : ks = (kids d dq).map fun x => infoC m x.1 x.2 :=
      List.map_congr_left fun x _ => (M.lookup x.1 x.2).2
    let i := node (nodeKey m d dq) (nodeKey m d dq * 31) (vmHere d) (varHere d) (fnHere d) (atHere d) ks
    have hi : i = infoC m d dq := by rw [infoC_eq, ← hks]
    withPtrAddr d (fun u => walk c0 qs0 (M.set (key u dq) d dq i hi) S)
      (fun _ _ => Subsingleton.elim _ _)

/-- `infoC m c qs`, and the memo with `c` and the nodes below it. -/
def query {m : Mode} (S : Squash (Memo m)) (c : CType) (qs : Quals) : Res m c qs :=
  if leaf c then (S, ⟨_, rfl⟩)
  else Squash.lift S fun M => walk c qs M [.enter c qs]

theorem query_eq {m : Mode} (S : Squash (Memo m)) (c : CType) (qs : Quals) :
    (query S c qs).2.1 = infoC m c qs := (query S c qs).2.2

/-! ## Printing the same

The class (`Info.classHex`) is a hash: two types that print differently
may have the same. A class is given to a type, then, only after checking
that it prints as the type the class was first given to (`samePrint`). -/

/-- Whether two array lengths print the same. -/
def lenEq (normal : Bool) : ArrayLen → ArrayLen → Bool
  | .fixed a, .fixed b => a == b
  | .incomplete, .incomplete => true
  | .variable a, .variable b => normal || a == b
  | .variable _, .unspecified | .unspecified, .variable _ => normal
  | .unspecified, .unspecified => true
  | _, _ => false

theorem lenEq_refl (normal : Bool) : ∀ n : ArrayLen, lenEq normal n n = true
  | .fixed _ | .incomplete | .variable _ | .unspecified => by simp [lenEq]

mutual
/-- The specification: whether `a` met with the qualifiers `qa` prints as
`b` met with `qb` (`normal` for `--emit=decls`). By structural recursion:
exponential on types shared in memory. -/
def peC (normal : Bool) : CType → Quals → CType → Quals → Bool
  | .pointer x, qa, .pointer y, qb => qbits qa == qbits qb && peQ normal x {} y {}
  | .array x n, qa, .array y n', qb => lenEq normal n n' && peQ normal x qa y qb
  | .function f, qa, .function g, qb => peF normal f qa g qb
  | .atomic x s a, qa, .atomic y s' a', qb =>
    s == s' && a == a' && qbits qa == qbits qb && peC normal x {} y {}
  | a, qa, b, qb => leaf a && CType.same a b && qbits qa == qbits qb
termination_by structural a => a
def peQ (normal : Bool) : QualType → Quals → QualType → Quals → Bool
  | .mk t q _, ea, .mk t' q' _, eb => peC normal t (qv q ea) t' (qv q' eb)
termination_by structural a => a
def peF (normal : Bool) : FunType → Quals → FunType → Quals → Bool
  | .mk r ps v p, qa, .mk r' ps' v' p', qb =>
    v == v' && p == p' && qbits qa == qbits qb && peQ normal r {} r' {} && peL normal ps ps'
termination_by structural f => f
def peL (normal : Bool) : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => peQ normal a {} b {} && peL normal as bs
  | _, _ => false
termination_by structural l => l
end

mutual
theorem peC_refl (normal : Bool) : ∀ (t : CType) (q : Quals), peC normal t q t q = true
  | .pointer a, _ => by simp [peC, peQ_refl normal a]
  | .array a n, _ => by simp [peC, peQ_refl normal a, lenEq_refl]
  | .function f, _ => by simp [peC, peF_refl normal f]
  | .atomic a _ _, _ => by simp [peC, peC_refl normal a]
  | .void, _ | .int _, _ | .enum _, _ | .float _, _ | .complex _, _ | .composite _, _ | .nullptr, _ => by
    simp [peC, leaf, TypeMemo.isLeaf, CType.same_refl]
theorem peQ_refl (normal : Bool) : ∀ (a : QualType) (e : Quals), peQ normal a e a e = true
  | .mk t _ _, _ => by simp [peQ, peC_refl normal t]
theorem peF_refl (normal : Bool) : ∀ (f : FunType) (q : Quals), peF normal f q f q = true
  | .mk r ps _ _, _ => by simp [peF, peQ_refl normal r, peL_refl normal ps]
theorem peL_refl (normal : Bool) : ∀ l : List QualType, peL normal l l = true
  | [] => by simp [peL]
  | a :: as => by simp [peL, peQ_refl normal a, peL_refl normal as]
end

/-- Whether two nodes print the same, but for their components. -/
def localEq (normal : Bool) : CType → Quals → CType → Quals → Bool
  | .pointer _, qa, .pointer _, qb => qbits qa == qbits qb
  | .array _ n, _, .array _ n', _ => lenEq normal n n'
  | .function (.mk _ _ v p), qa, .function (.mk _ _ v' p'), qb =>
    v == v' && p == p' && qbits qa == qbits qb
  | .atomic _ s a, qa, .atomic _ s' a', qb => s == s' && a == a' && qbits qa == qbits qb
  | a, qa, b, qb => leaf a && CType.same a b && qbits qa == qbits qb

/-- Whether two lists of components print the same, pair by pair. -/
def kidsEq (normal : Bool) (l l' : List (CType × Quals)) : Bool :=
  l.length == l'.length && (l.zip l').all fun (x, y) => peC normal x.1 x.2 y.1 y.2

theorem peL_eq (normal : Bool) : ∀ ps ps' : List QualType,
    peL normal ps ps' = kidsEq normal (ps.map fun p => (p.ty, qv p.quals {}))
      (ps'.map fun p => (p.ty, qv p.quals {}))
  | [], [] => by simp [peL, kidsEq]
  | [], _ :: _ | _ :: _, [] => by simp [peL, kidsEq]
  | .mk t q w :: ps, .mk t' q' w' :: ps' => by
    rw [peL, peL_eq normal ps ps']
    simp [kidsEq, peQ, QualType.ty, QualType.quals, Bool.and_left_comm]

/-- Two nodes print the same when they do but for their components, and
their components (`kids`) print the same. -/
theorem peC_eq (normal : Bool) (a : CType) (qa : Quals) (b : CType) (qb : Quals) :
    peC normal a qa b qb = (localEq normal a qa b qb && kidsEq normal (kids a qa) (kids b qb)) := by
  rw [peC.eq_def]
  cases a <;> cases b
  case pointer.pointer x y =>
    obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y; simp [peQ, localEq, kids, kidsEq]
  case array.array x n y n' =>
    obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y; simp [peQ, localEq, kids, kidsEq]
  case function.function f g =>
    obtain ⟨⟨_, _, _⟩, _, _, _⟩ := f; obtain ⟨⟨_, _, _⟩, _, _, _⟩ := g
    simp [peF, peQ, localEq, kids, kidsEq, peL_eq]
    cases peC normal _ _ _ _ <;> simp
  all_goals simp [localEq, kids, kidsEq, leaf, TypeMemo.isLeaf, CType.same]

instance (x : Bool) : Subsingleton { r : Bool // r = x } :=
  ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ => by subst ha; subst hb; rfl⟩

instance (x : Bool) : Inhabited { r : Bool // r = x } := ⟨⟨x, rfl⟩⟩

/-- Pairs of nodes compared, and whether they print the same, by key (the
keys of the two nodes, `key`). -/
structure PRaw where
  m : Std.HashMap (UInt64 × UInt64) (CType × Quals × CType × Quals × Bool) := {}

def PRaw.get (M : PRaw) (k : UInt64 × UInt64) (a : CType) (qa : Quals) (b : CType) (qb : Quals) :
    Option Bool :=
  match M.m[k]? with
  | some e =>
    if TypeMemo.same e.1 a && decide (e.2.1 = qa) && TypeMemo.same e.2.2.1 b && decide (e.2.2.2.1 = qb)
    then some e.2.2.2.2 else none
  | none => none

/-- A memo of pairs whose entries are correct. -/
def PMemo (normal : Bool) :=
  { M : PRaw // ∀ (k : UInt64 × UInt64) (e : CType × Quals × CType × Quals × Bool), M.m[k]? = some e →
      e.2.2.2.2 = peC normal e.1 e.2.1 e.2.2.1 e.2.2.2.1 }

def PMemo.empty (normal : Bool) : PMemo normal := ⟨{}, fun _ _ he => by simp at he⟩

instance (normal : Bool) : Inhabited (Squash (PMemo normal)) := ⟨Squash.mk (PMemo.empty normal)⟩

theorem PMemo.get_eq {normal : Bool} (M : PMemo normal) {k : UInt64 × UInt64} {a : CType} {qa : Quals}
    {b : CType} {qb : Quals} {r : Bool}
    (h : M.1.get k a qa b qb = some r) : r = peC normal a qa b qb := by
  simp only [PRaw.get] at h
  split at h
  next e he =>
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [← h, M.2 k e he, TypeMemo.same_eq hs.1.1.1, hs.1.1.2, TypeMemo.same_eq hs.1.2, hs.2]
    next => simp at h
  next => simp at h

def PMemo.set {normal : Bool} (M : PMemo normal) (k : UInt64 × UInt64) (a : CType) (qa : Quals)
    (b : CType) (qb : Quals) (r : Bool) (h : r = peC normal a qa b qb) : PMemo normal :=
  ⟨⟨M.1.m.insert k (a, qa, b, qb, r)⟩, fun k' e he => by
    simp only [Std.HashMap.getElem?_insert] at he
    split at he
    next =>
      simp only [Option.some.injEq] at he
      rw [← he]; exact h
    next => exact M.2 k' e he⟩

/-- The key of a pair: the keys of its nodes. -/
@[inline] def pkey (u : USize) (qa : Quals) (v : USize) (qb : Quals) : UInt64 × UInt64 :=
  (key u qa, key v qb)

/-- `peC` from the memo, if it has the pair (and otherwise directly). -/
def PMemo.fromMemo {normal : Bool} (M : PMemo normal) (a : CType) (qa : Quals) (b : CType) (qb : Quals) :
    { r : Bool // r = peC normal a qa b qb } :=
  withPtrAddr a (fun u => withPtrAddr b (fun v =>
    match h : M.1.get (pkey u qa v qb) a qa b qb with
    | some r => ⟨r, M.get_eq h⟩
    | none => ⟨_, rfl⟩)
    (fun _ _ => Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

/-- `peC`, decided directly: for a node without components, which `peC`
compares without recursion, for the same node met with the same
qualifiers (`peC_refl`), and from the memo for the other pairs it has
(and otherwise directly, as the fallback the proofs need, which the walk
does not take). -/
def PMemo.lookup {normal : Bool} (M : PMemo normal) (a : CType) (qa : Quals) (b : CType) (qb : Quals) :
    { r : Bool // r = peC normal a qa b qb } :=
  if leaf a then ⟨_, rfl⟩
  else if hq : qa = qb then
    ptrEqOr (f := fun x y => peC normal x qa y qb) withPtrEq (fun _ _ _ _ => rfl)
      (fun x => by subst hq; exact peC_refl normal x qa) a b fun _ => M.fromMemo a qa b qb
  else M.fromMemo a qa b qb

/-- A step of the walk of pairs. -/
inductive PItem where
  | enter (a : CType) (qa : Quals) (b : CType) (qb : Quals)
  | exit (a : CType) (qa : Quals) (b : CType) (qb : Quals)

/-- `enter` each pair of `l` and `l'` (in order: the last on top). -/
def pushPairs : List (CType × Quals) → List (CType × Quals) → List PItem → List PItem
  | x :: xs, y :: ys, S => pushPairs xs ys (.enter x.1 x.2 y.1 y.2 :: S)
  | _, _, S => S

/-- What `samePrint` returns. -/
abbrev PRes (normal : Bool) (a : CType) (qa : Quals) (b : CType) (qb : Quals) :=
  Squash (PMemo normal) × { r : Bool // r = peC normal a qa b qb }

/-- The walk of pairs, with an explicit stack (as `walk`): at `enter`, a
pair decided directly (a node without components, or the same node met
with the same qualifiers) or in the memo is skipped, one whose nodes differ
(`localEq`, or the numbers of their components) is added as not printing
the same, and the components of the others are entered before its exit;
at `exit`, the pairs of its components are in the memo (or decided
directly), and the pair is decided from them (`peC_eq`) and added. -/
partial def pwalk {normal : Bool} (a0 : CType) (qa0 : Quals) (b0 : CType) (qb0 : Quals) (M : PMemo normal) :
    List PItem → PRes normal a0 qa0 b0 qb0
  | [] => (Squash.mk M, M.lookup a0 qa0 b0 qb0)
  | .enter a qa b qb :: S =>
    if leaf a then pwalk a0 qa0 b0 qb0 M S
    else withPtrAddr a (fun u => withPtrAddr b (fun v =>
      -- (The same node met with the same qualifiers: decided directly,
      -- `PMemo.lookup`.)
      if (u == v && qa == qb) || (M.1.get (pkey u qa v qb) a qa b qb).isSome then pwalk a0 qa0 b0 qb0 M S
      else if hc : (localEq normal a qa b qb && (kids a qa).length == (kids b qb).length) = false then
        have h : false = peC normal a qa b qb := by rw [peC_eq, kidsEq, ← Bool.and_assoc, hc]; rfl
        pwalk a0 qa0 b0 qb0 (M.set (pkey u qa v qb) a qa b qb false h) S
      else pwalk a0 qa0 b0 qb0 M (pushPairs (kids a qa) (kids b qb) (.exit a qa b qb :: S)))
      (fun _ _ => Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit a qa b qb :: S =>
    let r := localEq normal a qa b qb && ((kids a qa).length == (kids b qb).length &&
      ((kids a qa).zip (kids b qb)).all fun (x, y) => (M.lookup x.1 x.2 y.1 y.2).1)
    have hr : r = peC normal a qa b qb := by
      rw [peC_eq]; simp only [r, kidsEq]
      congr 2; congr 1; funext p; exact (M.lookup p.1.1 p.1.2 p.2.1 p.2.2).2
    withPtrAddr a (fun u => withPtrAddr b (fun v => pwalk a0 qa0 b0 qb0 (M.set (pkey u qa v qb) a qa b qb r hr) S)
      (fun _ _ => Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _)

/-- Whether `a` met with `qa` prints as `b` met with `qb` (`peC`), and the
memo with the pairs compared. -/
def samePrint {normal : Bool} (S : Squash (PMemo normal)) (a : CType) (qa : Quals) (b : CType) (qb : Quals) :
    PRes normal a qa b qb :=
  Squash.lift S fun M => pwalk a qa b qb M [.enter a qa b qb]

/-- The text of a class, for the names of `--emit=c`'s typedefs before
they are numbered: 32 hexadecimal digits. -/
def Info.classHex (i : Info) : String :=
  let hex (x : UInt64) : String :=
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    String.ofList (List.replicate (16 - s.length) '0') ++ s
  hex i.h1 ++ hex i.h2

/-! ## Type identity without alignments

`CType.same` of the types without the alignments of aligned typedefs
(`CType.dropAlign`), without building them: `dropAlign` builds a tree,
exponentially larger than the type in memory for a chain of typedefs of
function types, where `sameNoAlign` takes the pointer-equality shortcut
at every level and compares each pair of the components of function types
once, through a memo (`naCM`, as `CType.sameM` does: two such types built
separately share nothing, issue #329). -/

mutual
def naC : CType → CType → Bool
  | .pointer a, .pointer b => naQ a b
  | .array a n, .array b m => naQ a b && n == m
  | .function f, .function g => naF f g
  | .atomic a s x, .atomic b s' y => naC a b && s == s' && x == y
  | a, b => CType.same a b
termination_by structural t => t
def naQ : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => naC t t' && q.printed == q'.printed
termination_by structural a => a
def naF : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' => naQ r r' && naL ps ps' && v == v' && p == p'
termination_by structural f => f
def naL : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => naQ a b && naL as bs
  | _, _ => false
termination_by structural l => l
end

mutual
theorem naC_refl : ∀ t : CType, naC t t = true
  | .pointer a => by simp [naC, naQ_refl a]
  | .array a _ => by simp [naC, naQ_refl a]
  | .function f => by simp [naC, naF_refl f]
  | .atomic a _ _ => by simp [naC, naC_refl a]
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => by
    simp [naC, CType.same_refl]
theorem naQ_refl : ∀ a : QualType, naQ a a = true
  | .mk t _ _ => by simp [naQ, naC_refl t]
theorem naF_refl : ∀ f : FunType, naF f f = true
  | .mk r ps _ _ => by simp [naF, naQ_refl r, naL_refl ps]
theorem naL_refl : ∀ l : List QualType, naL l l = true
  | [] => by simp [naL]
  | a :: as => by simp [naL, naQ_refl a, naL_refl as]
end

/-- What the walks of `naCM` return. -/
abbrev NaRes (x : Bool) := PairRes naC x

mutual
/-- `naC`, with the pointer-equality shortcut at every type, and each pair
of the components of function types through the memo (`PairMemo.part`).
(Each a `partial def` whose result carries its proof.) -/
partial def naCM (S : Squash (PairMemo naC)) (a b : CType) : NaRes (naC a b) :=
  PairMemo.sameOr (fun _ => true) naC_refl S a b fun _ =>
    match a, b with
    | .pointer x, .pointer y =>
      let r := naQM S x y
      ⟨r.1, by simp [naC, r.2]⟩
    | .array x n, .array y m =>
      if h : (n == m) = true then
        let r := naQM S x y
        ⟨r.1, by simp [naC, r.2, h]⟩
      else ⟨(S, false), by simp [naC, h]⟩
    | .function f, .function g =>
      let r := naFM S f g
      ⟨r.1, by simp [naC, r.2]⟩
    | .atomic x s a, .atomic y s' a' =>
      if h : (s == s' && a == a') = true then
        let r := naCM S x y
        ⟨r.1, by simp only [Bool.and_eq_true] at h; simp [naC, r.2, h]⟩
      else ⟨(S, false), by
        simp only [Bool.and_eq_true, not_and] at h
        simp only [naC]
        by_cases hs : (s == s') = true <;> simp_all⟩
    | a, b => ⟨(S, naC a b), rfl⟩

/-- `naQM`, its unqualified type through the memo when `part`. -/
partial def naQM' (part : Bool) (S : Squash (PairMemo naC)) (a b : QualType) : NaRes (naQ a b) :=
  match a, b with
  | .mk t q _, .mk t' q' _ =>
    if h : (q.printed == q'.printed) = true then
      let r := if part then PairMemo.part (fun _ => true) naC_refl S t t'
          (fun _ => ⟨naC t t', rfl⟩) fun S => naCM S t t'
        else naCM S t t'
      ⟨r.1, by simp [naQ, r.2, h]⟩
    else ⟨(S, false), by simp [naQ, h]⟩

partial def naQM (S : Squash (PairMemo naC)) (a b : QualType) : NaRes (naQ a b) :=
  naQM' false S a b

partial def naFM (S : Squash (PairMemo naC)) (f g : FunType) : NaRes (naF f g) :=
  match f, g with
  | .mk r ps v p, .mk r' ps' v' p' =>
    if h : (v == v' && p == p') = true then
      let rr := naQM' true S r r'
      if hr : rr.1.2 = true then
        let rl := naLM rr.1.1 ps ps'
        ⟨rl.1, by simp only [Bool.and_eq_true] at h; simp [naF, ← rr.2, hr, rl.2, h]⟩
      else ⟨(rr.1.1, false), by simp [naF, ← rr.2, hr]⟩
    else ⟨(S, false), by
      simp only [Bool.and_eq_true, not_and] at h
      simp only [naF]
      by_cases hv : (v == v') = true <;> simp_all⟩

partial def naLM (S : Squash (PairMemo naC)) (l l' : List QualType) : NaRes (naL l l') :=
  match l, l' with
  | [], [] => ⟨(S, true), by simp [naL]⟩
  | a :: as, b :: bs =>
    let r := naQM' true S a b
    if hr : r.1.2 = true then
      let rs := naLM r.1.1 as bs
      ⟨rs.1, by simp [naL, ← r.2, hr, rs.2]⟩
    else ⟨(r.1.1, false), by simp [naL, ← r.2, hr]⟩
  | [], _ :: _ | _ :: _, [] => ⟨(S, false), by simp [naL]⟩
end

/-- Whether two types are the same without the alignments of aligned
typedefs (`(a.dropAlign).same b.dropAlign`). By the structural `naC`, so
that the kernel reduces it; the compiled code computes it by `naCM`
(`@[csimp]`). -/
def sameNoAlign (a b : CType) : Bool := naC a b

/-- `sameNoAlign` of two qualified types (`(a.dropAlign).same b.dropAlign`). -/
def sameNoAlignQ (a b : QualType) : Bool := naQ a b

def sameNoAlignFast (a b : CType) : Bool := (naCM default a b).1.2
def sameNoAlignQFast (a b : QualType) : Bool := (naQM default a b).1.2

@[csimp] theorem sameNoAlign_eq_fast : @sameNoAlign = @sameNoAlignFast := by
  funext a b; exact (naCM default a b).2.symm
@[csimp] theorem sameNoAlignQ_eq_fast : @sameNoAlignQ = @sameNoAlignQFast := by
  funext a b; exact (naQM default a b).2.symm

/-- Whether `t` is variably modified (`CType.isVM`), with the `[*]` bounds
of a parameter's type counted as variable (C11 6.7.6p3). -/
partial def varBound : CType → Bool
  | .array e n => (n matches .variable _ | .unspecified) || varBound e.ty
  | .pointer q => varBound q.ty
  | .function f => varBound f.ret.ty
  | .atomic b _ _ => varBound b
  | _ => false

/-- The class of a scalar type for a cast (C11 6.5.4p2, p4): an integer
(enumerated types included), a real or complex floating type, or a
pointer; `none` for any other. -/
def castClass : CType → Option Nat
  | .int _ | .enum _ => some 0
  | .float _ | .complex _ => some 1
  | .pointer _ => some 2
  | _ => none

/-- Whether a cast converts a value of type `a` to the type `q`: `a` is
`q`, or both are scalar and the cast is not between a pointer and a
floating type (C11 6.5.4p2, p4). -/
def castConverts (a q : CType) : Bool :=
  a.same q || match castClass a, castClass q with
    | some x, some y => !(x == 1 && y == 2) && !(x == 2 && y == 1)
    | _, _ => false

/-- Whether a call without a prototype, of the (promoted) arguments
`args`, of a function the output declares with the prototype `pt`, is
printed as a call of it with each argument converted to its parameter's
type (`Emit.callArgs`), or else through a cast of the function to the
pointer to the call's type, `((int (*)())f)(1, 2)` (`Emit.castCallee`):
when `pt` is not variadic, the call has as many arguments as it has
parameters, and a cast converts each to its parameter's type (#398: the
prototype may be one of a declaration no longer in scope, or of a later
one, and the call `f(1, 2)` or `f(1.0)` not one it allows). -/
def argsFitPrototype (pt : FunType) (args : Array CType) : Bool :=
  !pt.prototyped || pt.variadic ||
    (pt.params.length == args.size && (args.toList.zip pt.params).all fun (a, q) =>
      -- (A cast to a parameter type with `[*]` bounds cannot be printed:
      -- the output leaves that conversion implicit.)
      a.same q.valueType.ty || (castConverts a q.valueType.ty && !varBound q.ty))

/-- Whether a direct call of type `ft` (the callee's type where the call
is, C11 6.2.7p4) of a function the output declares with the type `pt`,
with the (promoted) arguments `args`, is printed through a cast of the
function to the pointer to `ft` (`Emit.castCallee?`, #398): with a
prototype, when `ft` is not `pt` (`pt` may have a declaration's prototype
that is not in scope there, `extern int f(int (*)[3]);` in another block,
or a later declaration's), unless a parameter has a variably modified
type, which a cast cannot write; without one, when its return type is not
`pt`'s or the arguments do not fit `pt` (`argsFitPrototype`). -/
def calleeCast (ft pt : FunType) (args : Array CType) : Bool :=
  if ft.prototyped then
    !(CType.function ft).same (.function pt) && !ft.params.any (varBound ·.ty) && !varBound ft.ret.ty
  -- (The call's result has the return type `ft` gives it, which a
  -- compatible `pt` need not give: `enum E` for `int`.)
  else !ft.ret.ty.same pt.ret.ty || !argsFitPrototype pt args

end LeanCFrontend.Emit.TypeNames

namespace LeanCFrontend.Emit

open LeanCFrontend.Ast

/-- The operand of an implicit `nullToPointer` conversion of an operand of
a comparison or an arm of a conditional to the type `other` of the other
operand: C converts the null pointer constant to that type implicitly
(6.5.9p5, 6.5.15p6), so it is printed bare, `p == (void *)0`, not cast. A
cast would name the type as the program has it at this point, which the
output may not: a bound that the other operand sets (`(void *)0 != (int
(*)[n++])0`, unsequenced with it), or an array type a later declaration
completes (`(void *)0 == &a` before `int a[2];`, #327). `--emit=decls`
drops the conversion likewise (`Normal.simp`). -/
def implicitNull (x : Ast.Expr) (other : CType) : Ast.Expr :=
  match x.node with
  | .conv .nullToPointer y false _ _ => if x.ty.ty.same other then y else x
  | _ => x


/-! ### Volatile zero and string steps

Shared by `--emit=c` and its normalisation (`Normal.lean`), which must
print them alike. -/

/-- Whether some part of an object of type `t` (the type, an element or a
member, recursively, through `_Atomic`) is volatile. -/
partial def hasVolatilePartIn (comps : Array Composite) (t : QualType) : Bool :=
  t.quals.volatile ||
  match t.ty.nonAtomic with
  | .array e _ => hasVolatilePartIn comps e
  | .composite id => (comps[id]?.map fun c => c.members.any (hasVolatilePartIn comps ·.type)).getD false
  | _ => false

/-- Whether the subobject at `path` of an object of type `t` has a volatile
part, a qualifier of the object or of a member on the way included. -/
def volatileAtPath (comps : Array Composite) (t : QualType) (path : Array SubobjectStep) : Bool := Id.run do
  let mut q := t
  let mut vol := t.quals.volatile
  for st in path do
    match st, q.ty with
    | .member cid i, _ =>
      match comps[cid]? >>= (·.members[i]?) with
      | some m => q := m.type
      | none => pure ()
    | .element _, .array e _ => q := e
    | _, _ => pure ()
    vol := vol || q.quals.volatile
  return vol || hasVolatilePartIn comps q

/-- The bytes a string step writes: each of the first `count` code units,
little-endian in `size` bytes (both targets are little-endian), then zeros
to the `n` elements. -/
def stringStepBytes (units : Array Nat) (count n size : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for k in [0:n] do
    let u := if k < count then units[k]?.getD 0 else 0
    for b in [0:size] do out := out.push ((u >>> (8 * b)) % 256)
  return out

/-- The writes of `bytes` into the object `tgt` one by one, through
`volatile unsigned char` lvalues: `*((volatile unsigned char *)&tgt + k) =
(unsigned char)b`. How `--emit=c` performs a zero or string step of a
subobject with a volatile part, whose writes GCC may drop from a
`__builtin_memcpy` with the volatility cast away (#342). -/
def volatileByteStores (tgt : Expr) (bytes : Array Nat) : Array Expr :=
  let uc : QualType := .ofType (.int .uchar)
  let vuc : QualType := .mk (.int .uchar) { volatile := true } none
  let pt : QualType := .ofType (.pointer vuc)
  let addr : Expr := .mk (.addrOf tgt) (.ofType (.pointer tgt.ty)) .rvalue default
  let p : Expr := .mk (.conv .pointerToPointer addr true false []) pt .rvalue default
  (bytes.zipIdx).map fun (b, k) =>
    let sum : Expr := .mk (.ptrAdd p (.mk (.intConst k) (.ofType (.int .int)) .rvalue default) 1 false) pt .rvalue default
    let lv : Expr := .mk (.deref sum false) vuc .lvalue default
    .mk (.assign lv (.mk (.intConst b) uc .rvalue default)) uc .rvalue default

end LeanCFrontend.Emit
