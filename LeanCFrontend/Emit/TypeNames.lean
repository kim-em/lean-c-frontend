/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.TypeMemo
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
  for `--emit=c`, it has no variable length array anywhere (`Info.vm`: such
  a type depends on the block it is printed in, and is printed in full). A
  type of at most `limit` nodes is never named, nor is anything in it, so
  the output for every program without larger types is what it was before
  names were generated;
- two types get the same name when they print the same: their *class* is a
  128-bit hash (`Info.h1`, `Info.h2`) of exactly what the printer prints,
  without the typedef names the types were written with or the alignments
  of aligned typedefs, with the qualifiers of an array on its elements (as
  both printers print them), and, for `--emit=decls`, variable length
  array bounds as `*`.

`infoC` is the specification, by structural recursion (exponential on such
types). `query` computes it through a memo of the nodes it has met, keyed
by their address in memory (`withPtrAddr`) and the qualifiers they are
met with, with an explicit stack, as `TypeMemo.walk` does, so that a type
as deep as a long chain of pointers does not use the native stack. The
memo is a `Squash` of a memo whose entries are correct, so that `query`'s
result does not depend on the addresses (`query_eq`).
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
  /-- Whether it mentions `_Atomic` anywhere, parameter types included. -/
  atomic : Bool
  /-- Its class: a 128-bit hash of what the printer prints. -/
  h1 : UInt64
  h2 : UInt64
  deriving Inhabited

/-- Whether a type is printed by name: `normal` for `--emit=decls`, where
variable length arrays print as `[*]` and so may be named too. -/
@[inline] def Info.named (normal : Bool) (i : Info) : Bool :=
  i.tree > limit && (normal || !i.vm)

/-- A node with the key `k1`, `k2` and the components `kids`. -/
def node (k1 k2 : UInt64) (vmHere atHere : Bool) (kids : List Info) : Info :=
  { tree := min (limit + 1) (kids.foldl (fun a i => a + i.tree) 1)
    vm := vmHere || kids.any (·.vm)
    atomic := atHere || kids.any (·.atomic)
    h1 := kids.foldl (fun h i => mixHash h i.h1) (mixHash k1 (UInt64.ofNat kids.length))
    h2 := kids.foldl (fun h i => mixHash (mixHash h 0x2545F4914F6CDD1D) i.h2) (mixHash k2 0x5851F42D4C957F2D) }

/-- The C qualifiers as bits. -/
@[inline] def qbits (q : Quals) : UInt64 :=
  (if q.const then 1 else 0) + (if q.volatile then 2 else 0) + (if q.restrict then 4 else 0)

/-- The qualifiers a component is printed with: its own, and those of the
array it is the element of (`extra`). -/
@[inline] def qv (q extra : Quals) : Quals := (q.union extra).cvr

/-- The key of a node, without its components: what the printer prints at
it. `--emit=c` (`normal` false) prints no qualifiers on a function type, and
variable length array bounds by name; `--emit=decls` prints the qualifiers
of a function type, and every variable length array bound as `*`. -/
def nodeKey (normal : Bool) : CType → Quals → UInt64
  | .void, q => mixHash 1 (qbits q)
  | .int k, q => mixHash (mixHash 2 (hash k)) (qbits q)
  | .enum i, q => mixHash (mixHash 3 (hash i)) (qbits q)
  | .float k, q => mixHash (mixHash 4 (hash k)) (qbits q)
  | .complex k, q => mixHash (mixHash 5 (hash k)) (qbits q)
  | .pointer _, q => mixHash 6 (qbits q)
  | .array _ n, _ =>
    mixHash 7 (match n with
      | .fixed k => mixHash 1 (hash k)
      | .incomplete => 2
      | .variable b => if normal then 3 else mixHash 4 (hash b)
      | .unspecified => 3)
  | .function (.mk _ _ v p), q =>
    mixHash (mixHash (mixHash 8 (hash v)) (hash p)) (if normal then qbits q else 0)
  | .composite i, q => mixHash (mixHash 9 (hash i)) (qbits q)
  | .nullptr, q => mixHash 10 (qbits q)
  | .atomic _ s a, q => mixHash (mixHash (mixHash 11 (hash s)) (hash a)) (qbits q)

/-- Whether a node is a variable length array. -/
def vmHere : CType → Bool
  | .array _ (.variable _) | .array _ .unspecified => true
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
def infoC (normal : Bool) : CType → Quals → Info
  | .pointer p, qs => node (nodeKey normal (.pointer p) qs) (nodeKey normal (.pointer p) qs * 31) false false
      [infoQ normal p {}]
  | .array e n, qs => node (nodeKey normal (.array e n) qs) (nodeKey normal (.array e n) qs * 31)
      (vmHere (.array e n)) false [infoQ normal e qs]
  | .function f, qs => infoF normal f qs
  | .atomic b s a, qs => node (nodeKey normal (.atomic b s a) qs) (nodeKey normal (.atomic b s a) qs * 31)
      false true [infoC normal b {}]
  | c, qs => node (nodeKey normal c qs) (nodeKey normal c qs * 31) false false []
termination_by structural c => c
def infoQ (normal : Bool) : QualType → Quals → Info
  | .mk t q _, extra => infoC normal t (qv q extra)
termination_by structural q => q
def infoF (normal : Bool) : FunType → Quals → Info
  | .mk r ps v p, qs =>
    node (nodeKey normal (.function (.mk r ps v p)) qs) (nodeKey normal (.function (.mk r ps v p)) qs * 31)
      false false (infoQ normal r {} :: infoL normal ps)
termination_by structural f => f
def infoL (normal : Bool) : List QualType → List Info
  | [] => []
  | p :: ps => infoQ normal p {} :: infoL normal ps
termination_by structural l => l
end

theorem infoL_eq (normal : Bool) : ∀ ps : List QualType,
    infoL normal ps = ps.map fun p => infoC normal p.ty (qv p.quals {})
  | [] => by simp [infoL]
  | .mk t q w :: ps => by simp [infoL, infoQ, infoL_eq normal ps, QualType.ty, QualType.quals]

/-- A node from its components (`kids`): every node is one. -/
theorem infoC_eq (normal : Bool) (c : CType) (qs : Quals) :
    infoC normal c qs = node (nodeKey normal c qs) (nodeKey normal c qs * 31) (vmHere c)
      (atHere c) ((kids c qs).map fun d => infoC normal d.1 d.2) := by
  cases c with
  | pointer p => obtain ⟨t, q, w⟩ := p; simp [infoC, infoQ, kids, vmHere, atHere]
  | array e n =>
    obtain ⟨t, q, w⟩ := e
    cases n <;> simp [infoC, infoQ, kids, vmHere, atHere]
  | function f =>
    obtain ⟨⟨rt, rq, rw⟩, ps, v, p⟩ := f
    simp [infoC, infoF, infoQ, kids, vmHere, atHere, infoL_eq, Function.comp_def]
  | atomic b s a => simp [infoC, kids, vmHere, atHere]
  | _ => simp [infoC, kids, vmHere, atHere]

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
def Memo (normal : Bool) :=
  { M : Raw // ∀ (k : UInt64) (e : CType × Quals × Info), M.m[k]? = some e → e.2.2 = infoC normal e.1 e.2.1 }

def Memo.empty (normal : Bool) : Memo normal := ⟨{}, fun k e he => by simp at he⟩

instance (normal : Bool) : Inhabited (Squash (Memo normal)) := ⟨Squash.mk (Memo.empty normal)⟩

theorem Memo.get_eq {normal : Bool} (M : Memo normal) {k : UInt64} {c : CType} {qs : Quals} {i : Info}
    (h : M.1.get k c qs = some i) : i = infoC normal c qs := by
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

def Memo.set {normal : Bool} (M : Memo normal) (k : UInt64) (c : CType) (qs : Quals) (i : Info)
    (h : i = infoC normal c qs) : Memo normal :=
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
def Memo.lookup {normal : Bool} (M : Memo normal) (c : CType) (qs : Quals) :
    { i : Info // i = infoC normal c qs } :=
  if leaf c then ⟨_, rfl⟩
  else withPtrAddr c (fun u =>
    match h : M.1.get (key u qs) c qs with
    | some i => ⟨i, M.get_eq h⟩
    | none => ⟨_, rfl⟩)
    (fun _ _ => Subsingleton.elim _ _)

/-- What `query` returns. -/
abbrev Res (normal : Bool) (c : CType) (qs : Quals) :=
  Squash (Memo normal) × { i : Info // i = infoC normal c qs }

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
partial def walk {normal : Bool} (c0 : CType) (qs0 : Quals) (M : Memo normal) :
    List Item → Res normal c0 qs0
  | [] => (Squash.mk M, M.lookup c0 qs0)
  | .enter d dq :: S =>
    if leaf d then walk c0 qs0 M S
    else withPtrAddr d (fun u =>
      if (M.1.get (key u dq) d dq).isSome then walk c0 qs0 M S
      else walk c0 qs0 M (pushEnters (kids d dq) (.exit d dq :: S)))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit d dq :: S =>
    let ks := (kids d dq).map fun x => (M.lookup x.1 x.2).1
    have hks : ks = (kids d dq).map fun x => infoC normal x.1 x.2 :=
      List.map_congr_left fun x _ => (M.lookup x.1 x.2).2
    let i := node (nodeKey normal d dq) (nodeKey normal d dq * 31) (vmHere d) (atHere d) ks
    have hi : i = infoC normal d dq := by rw [infoC_eq, ← hks]
    withPtrAddr d (fun u => walk c0 qs0 (M.set (key u dq) d dq i hi) S)
      (fun _ _ => Subsingleton.elim _ _)

/-- `infoC normal c qs`, and the memo with `c` and the nodes below it. -/
def query {normal : Bool} (S : Squash (Memo normal)) (c : CType) (qs : Quals) : Res normal c qs :=
  if leaf c then (S, ⟨_, rfl⟩)
  else Squash.lift S fun M => walk c qs M [.enter c qs]

theorem query_eq {normal : Bool} (S : Squash (Memo normal)) (c : CType) (qs : Quals) :
    (query S c qs).2.1 = infoC normal c qs := (query S c qs).2.2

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
at every level (as `CType.sameP` does). -/

mutual
def naC : CType → CType → Bool
  | .pointer a, .pointer b => naQ a b
  | .array a n, .array b m => naQ a b && n == m
  | .function f, .function g => naF f g
  | .atomic a s x, .atomic b s' y => naC a b && s == s' && x == y
  | a, b => CType.same a b
termination_by structural t => t
def naQ : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => naC t t' && q.cvr == q'.cvr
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

mutual
def naCP (a b : CType) : { r : Bool // r = naC a b } :=
  ptrEqOr withPtrEq (fun _ _ _ _ => rfl) naC_refl a b fun _ =>
    match a, b with
    | .pointer x, .pointer y => ⟨(naQP x y).1, by simp [naC, (naQP x y).2]⟩
    | .array x n, .array y m => ⟨(naQP x y).1 && n == m, by simp [naC, (naQP x y).2]⟩
    | .function f, .function g => ⟨(naFP f g).1, by simp [naC, (naFP f g).2]⟩
    | .atomic x s a, .atomic y s' a' =>
      ⟨(naCP x y).1 && s == s' && a == a', by simp [naC, (naCP x y).2]⟩
    | a, b => ⟨naC a b, rfl⟩
termination_by structural a
def naQP (a b : QualType) : { r : Bool // r = naQ a b } :=
  ptrEqOr withPtrEq (fun _ _ _ _ => rfl) naQ_refl a b fun _ =>
    match a, b with
    | .mk t q _, .mk t' q' _ => ⟨(naCP t t').1 && q.cvr == q'.cvr, by simp [naQ, (naCP t t').2]⟩
termination_by structural a
def naFP : (f g : FunType) → { r : Bool // r = naF f g }
  | .mk r ps v p, .mk r' ps' v' p' =>
    ⟨(naQP r r').1 && (naLP ps ps').1 && v == v' && p == p', by
      simp [naF, (naQP r r').2, (naLP ps ps').2]⟩
termination_by structural f => f
def naLP : (l l' : List QualType) → { r : Bool // r = naL l l' }
  | [], [] => ⟨true, by simp [naL]⟩
  | a :: as, b :: bs => ⟨(naQP a b).1 && (naLP as bs).1, by simp [naL, (naQP a b).2, (naLP as bs).2]⟩
  | [], _ :: _ | _ :: _, [] => ⟨false, by simp [naL]⟩
termination_by structural l => l
end

/-- Whether two types are the same without the alignments of aligned
typedefs (`(a.dropAlign).same b.dropAlign`). -/
def sameNoAlign (a b : CType) : Bool := (naCP a b).1

/-- `sameNoAlign` of two qualified types (`(a.dropAlign).same b.dropAlign`). -/
def sameNoAlignQ (a b : QualType) : Bool := (naQP a b).1

end LeanCFrontend.Emit.TypeNames
