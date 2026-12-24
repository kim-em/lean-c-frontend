/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.TypeIntern
import Std.Data.HashMap

/-!
# Properties of shared types, decided once per component

The elaborator shares the components of types (`TypeIntern`), so the types
of a program form a graph with linearly many nodes whose trees may be
exponentially larger (a chain of typedefs, each a function type taking and
returning the one before), and a chain of typedefs, each adding a level to
the one before, makes each type as deep as the chain. A property decided
by walking the type down its components (`DagProp.holds`) takes time
proportional to the tree at each type it is asked of: quadratic over a
chain, exponential over a chain of function types.

`query` decides such a property through a memo (`Cache`) of the nodes it
has decided, keyed by their address in memory (`withPtrAddr`): a node met
again, through another type or another path of the same one, is looked up
in constant time, and two nodes are never compared structurally. Two nodes
that are equal but built separately are decided separately, each once.

The memo is a `Squash` of a memo whose entries are correct (`Memo`), so
that what `query` returns does not depend on the addresses (`withPtrAddr`
asks this): its answer is the property (`query_eq`), and any two memos are
equal. The walk is iterative, with an explicit stack, so that a type as deep
as a long chain does not use the native stack.

A lookup finds an entry by pointer equality (`same`). Its fallback, the
structural comparison `TypeIntern.typeEqC`, which the proofs need, is never
taken: an entry is found under the key of its own address, and the memo
keeps its node alive, so no other node has that address.
-/

namespace LeanCFrontend.Ast.TypeMemo

open LeanCFrontend.Ast

/-- The sum of the sizes of a list of types. -/
noncomputable def sizeSum : List CType → Nat
  | [] => 0
  | c :: cs => sizeOf c + sizeSum cs

theorem le_sizeSum {d : CType} : ∀ {l : List CType}, d ∈ l → sizeOf d ≤ sizeSum l
  | _ :: _, .head _ => by simp only [sizeSum]; omega
  | _ :: _, .tail _ h => by simp only [sizeSum]; have := le_sizeSum h; omega

theorem sizeSum_append : ∀ (l l' : List CType), sizeSum (l ++ l') = sizeSum l + sizeSum l'
  | [], _ => by simp [sizeSum]
  | c :: cs, l' => by simp only [List.cons_append, sizeSum, sizeSum_append cs l']; omega

/-- Whether an unqualified type has no component type (compared directly,
not through the memo; not recorded in the memos of `DagProp`s). -/
@[inline] def isLeaf : CType → Bool
  | .pointer _ | .array .. | .function _ | .atomic .. => false
  | _ => true

/-- A property of types decided node by node: `here` at each node, and
recursively at its `children`, which are smaller. -/
structure DagProp where
  here : CType → Bool
  children : CType → List CType
  children_lt : ∀ c, sizeSum (children c) < sizeOf c
  /-- Whether `children` is cheap to compute at a node: the direct walk of
  small types (`shallow`) gives up at a node where it is not, rather than
  build a long list of children only to run out of its budget (a function
  type with many parameters, issue #245). -/
  cheap : CType → Bool := fun _ => true
  /-- Nodes without children, told at once (without building `children`):
  the walk does not record them, and a lookup decides them by `here`, so
  that the memos hold only the nodes with components. -/
  leaf : CType → Bool := fun _ => false
  leaf_children : ∀ c, leaf c = true → children c = [] := by intro c h; simp at h
  /-- A node that holds `here` and has one component, told at once (without
  building `children`): `Memo.peekS` walks a chain of such nodes directly. -/
  chain : CType → Bool := fun _ => false
  /-- The component of a `chain` node (a projection, which allocates
  nothing). -/
  chainChild : CType → CType := id
  chain_spec : ∀ c, chain c = true → here c = true ∧ children c = [chainChild c] := by
    intro c h; simp at h

namespace DagProp

variable (D : DagProp)

/-- The property: `here` at the type and at every node below it. -/
def holds (c : CType) : Bool :=
  D.here c && (D.children c).attach.all fun d => holds d.1
termination_by sizeOf c
decreasing_by exact Nat.lt_of_le_of_lt (le_sizeSum d.2) (D.children_lt c)

theorem holds_eq (c : CType) :
    D.holds c = (D.here c && (D.children c).all D.holds) := by
  rw [holds]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]

/-- At a `chain` node, the property is its component's. -/
theorem chain_holds {c : CType} (h : D.chain c = true) : D.holds c = D.holds (D.chainChild c) := by
  obtain ⟨h1, h2⟩ := D.chain_spec c h
  rw [D.holds_eq c, h1, h2]
  simp

theorem chain_lt {c : CType} (h : D.chain c = true) : sizeOf (D.chainChild c) < sizeOf c := by
  have := D.children_lt c
  rw [(D.chain_spec c h).2] at this
  simp only [TypeMemo.sizeSum] at this
  omega

end DagProp

/-- Equality of types by their address in memory, with structural equality
as the fallback the proofs need (never taken by `Raw.get`). -/
def same (e c : CType) : Bool :=
  withPtrEq e c (fun _ => TypeIntern.typeEqC e c) (fun h => h ▸ TypeIntern.typeEqC_refl e)

theorem same_eq {e c : CType} (h : same e c = true) : e = c := by
  simp only [same, withPtrEq] at h
  exact TypeIntern.typeEqC_iff.1 h

/-- Decided nodes and their results, by key (their address: one node per
key). -/
structure Raw where
  m : Std.HashMap UInt64 (CType × Bool) := {}

/-- The result recorded for `c` under key `k`. -/
def Raw.get (M : Raw) (k : UInt64) (c : CType) : Option Bool :=
  match M.m[k]? with
  | some e => if same e.1 c then some e.2 else none
  | none => none

/-- Record result `b` for `c` under key `k`. -/
def Raw.set (M : Raw) (k : UInt64) (c : CType) (b : Bool) : Raw :=
  ⟨M.m.insert k (c, b)⟩

/-- A memo whose results are correct. -/
def Memo (D : DagProp) :=
  { M : Raw // ∀ (k : UInt64) (e : CType × Bool), M.m[k]? = some e → e.2 = D.holds e.1 }

/-- The memo `query` uses: any two are equal, so that its result does not
depend on the addresses its keys are. -/
abbrev Cache (D : DagProp) := Squash (Memo D)

def Cache.empty (D : DagProp) : Cache D :=
  Squash.mk ⟨{}, fun k e he => by simp at he⟩

instance (D : DagProp) : Inhabited (Cache D) := ⟨Cache.empty D⟩

variable {D : DagProp}

theorem Memo.get_eq (M : Memo D) {k : UInt64} {c : CType} {b : Bool}
    (h : M.1.get k c = some b) : b = D.holds c := by
  simp only [Raw.get] at h
  split at h
  next e he =>
    split at h
    next hs =>
      simp only [Option.some.injEq] at h
      rw [← h, M.2 k e he, same_eq hs]
    next => simp at h
  next => simp at h

/-- Record a correct result. -/
def Memo.set (M : Memo D) (k : UInt64) (c : CType) (b : Bool) (h : b = D.holds c) : Memo D :=
  ⟨M.1.set k c b, fun k' e he => by
    simp only [Raw.set, Std.HashMap.getElem?_insert] at he
    split at he
    next =>
      simp only [Option.some.injEq] at he
      rw [← he]; exact h
    next => exact M.2 k' e he⟩

/-- The key of a node at address `u`: the address without its alignment
bits. The hash map's index keeps the low bits of its key (with higher bits
folded in), so nodes allocated close together, as the nodes of a type
usually are, land in nearby buckets, which keeps lookups in a large memo
from missing the processor's caches at every node. -/
@[inline] def key (u : USize) : UInt64 := u.toUInt64 >>> 3

/-- `D.holds c`, through the memo where it has `c`. -/
@[specialize D] def Memo.lookup (M : Memo D) (c : CType) : Bool :=
  withPtrAddr c (fun u => (M.1.get (key u) c).getD (D.holds c)) fun u₁ u₂ => by
    have hk : ∀ u : USize, (M.1.get (key u) c).getD (D.holds c) = D.holds c := fun u => by
      cases h : M.1.get (key u) c
      · rfl
      · exact M.get_eq h
    rw [hk, hk]

theorem Memo.lookup_eq (M : Memo D) (c : CType) : M.lookup c = D.holds c := by
  simp only [Memo.lookup, withPtrAddr]
  cases h : M.1.get (key 0) c
  · rfl
  · exact M.get_eq h

/-- The empty memo. -/
def Memo.empty : Memo D := ⟨{}, fun k e he => by simp at he⟩

/-- `D.holds c`, through the memo `M` where it has `c`, and otherwise
through `G`. -/
@[inline] def Memo.get2 (M G : Memo D) (k : UInt64) (c : CType) : Bool :=
  match M.1.get k c with
  | some b => b
  | none =>
    match G.1.get k c with
    | some b => b
    | none => D.holds c

theorem Memo.get2_eq (M G : Memo D) (k : UInt64) (c : CType) : M.get2 G k c = D.holds c := by
  simp only [Memo.get2]
  cases h : M.1.get k c
  · cases h' : G.1.get k c
    · rfl
    · exact G.get_eq h'
  · exact M.get_eq h

theorem DagProp.holds_leaf (D : DagProp) {c : CType} (h : D.leaf c = true) : D.holds c = D.here c := by
  rw [D.holds_eq, D.leaf_children c h, List.all_nil, Bool.and_true]

/-- `D.holds c`: at once at a leaf (`DagProp.leaf`), and otherwise through
the memo `M` where it has `c`, and otherwise through `G`. -/
@[inline] def Memo.lookup2 (M G : Memo D) (c : CType) : Bool :=
  if D.leaf c then D.here c
  else withPtrAddr c (fun u => M.get2 G (key u) c) fun u₁ u₂ => by rw [Memo.get2_eq, Memo.get2_eq]

theorem Memo.lookup2_eq (M G : Memo D) (c : CType) : M.lookup2 G c = D.holds c := by
  unfold Memo.lookup2
  split
  next h => exact (D.holds_leaf h).symm
  next => simp only [withPtrAddr, Memo.get2_eq]

/-- A step of the walk: decide a node's children, then the node. -/
inductive Item where
  | enter (c : CType)
  | exit (c : CType)

noncomputable def Item.weight : Item → Nat
  | .enter c => 2 * sizeOf c
  | .exit _ => 1

noncomputable def weightSum : List Item → Nat
  | [] => 0
  | i :: is => i.weight + weightSum is

/-- `enter` each of `l` (the last on top), tail recursively. -/
def pushEnters : List CType → List Item → List Item
  | [], S => S
  | c :: cs, S => pushEnters cs (.enter c :: S)

theorem weightSum_pushEnters : ∀ (l : List CType) (S : List Item),
    weightSum (pushEnters l S) = 2 * sizeSum l + weightSum S
  | [], _ => by simp [sizeSum, pushEnters]
  | c :: cs, S => by
    simp only [pushEnters, weightSum_pushEnters cs, weightSum, Item.weight, sizeSum]
    omega

theorem sizeOf_pos (c : CType) : 0 < sizeOf c := by
  cases c <;> simp <;> omega

/-- What `query` returns: the property of `c`, and the memo. -/
abbrev Res (D : DagProp) (c : CType) := { r : Bool × Cache D // r.1 = D.holds c }

instance (c : CType) : Subsingleton (Res D c) :=
  ⟨fun ⟨⟨a, x⟩, ha⟩ ⟨⟨b, y⟩, hb⟩ => by
    have : a = b := ha.trans hb.symm
    subst this
    cases Subsingleton.elim x y
    rfl⟩

/-! The walks take the fields of a `DagProp` as arguments (`D₀`; `walk`,
`DagProp.shallow` and `Memo.peekS` pass them), so that the compiler
specialises them for the functions of each `DagProp` they are called with
(`tyDag t p` and `vmDag`, inlined), which they then call directly, not as
closures. (It would not specialise them for `D` itself: `tyDag t p` depends
on `t` and `p`.) -/

section Walk
variable (here : CType → Bool) (children : CType → List CType)
  (children_lt : ∀ c, sizeSum (children c) < sizeOf c) (cheap leaf : CType → Bool)
  (leaf_children : ∀ c, leaf c = true → children c = []) (chain : CType → Bool)
  (chainChild : CType → CType)
  (chain_spec : ∀ c, chain c = true → here c = true ∧ children c = [chainChild c])

/-- The `DagProp` of these fields. -/
local notation "D₀" => DagProp.mk here children children_lt cheap leaf leaf_children chain chainChild chain_spec

/-- `Memo.lookup2` for `D₀`, whose fallback (which the walk never takes)
decides `D.holds` for a `D` equal to `D₀` passed in: the walk specialised
for `D₀`'s fields would otherwise build `D₀` (a closure for each field that
depends on the walk's arguments, and the structure) at every step, only to
drop it (allocations per node walked, most of block-chain-params' check). -/
@[inline] def lookupF (D : DagProp) (hD : D = D₀) (M G : Memo D₀) (c : CType) : Bool :=
  if leaf c then here c
  else withPtrAddr c (fun u => Memo.get2 (D := D) (hD ▸ M) (hD ▸ G) (key u) c)
    fun _ _ => by rw [Memo.get2_eq, Memo.get2_eq]

theorem lookupF_eq (D : DagProp) (hD : D = D₀) (M G : Memo D₀) (c : CType) :
    lookupF here children children_lt cheap leaf leaf_children chain chainChild chain_spec D hD M G c =
      (D₀).holds c := by
  subst hD
  exact M.lookup2_eq G c

/-- The walk, with an explicit stack: at `enter d`, a node in the memo `M`,
or in the memo `G`, which the walk only reads, is skipped, and otherwise its
children are entered before its exit; at `exit d`, its children are in one
of the memos, and `d` is decided from them and added to `M`. A `chain`
node's one component is entered, and its result read, directly, without
the list of its children. `D` is `D₀`, passed as it is, for the lookups'
fallback (`lookupF`). -/
@[specialize] def walkF (D : DagProp) (hD : D = D₀) (c : CType) (M G : Memo D₀) :
    List Item → Res D₀ c
  | [] => ⟨(lookupF here children children_lt cheap leaf leaf_children chain chainChild chain_spec
      D hD M G c, Squash.mk M), lookupF_eq _ _ _ _ _ _ _ _ _ D hD M G c⟩
  | .enter d :: S =>
    if (D₀).leaf d then walkF D hD c M G S
    else withPtrAddr d (fun u =>
      if (M.1.get (key u) d).isSome || (G.1.get (key u) d).isSome then walkF D hD c M G S
      else if hc : (D₀).chain d then walkF D hD c M G (.enter ((D₀).chainChild d) :: .exit d :: S)
      else walkF D hD c M G (pushEnters ((D₀).children d) (.exit d :: S)))
      (fun _ _ => Subsingleton.elim _ _)
  | .exit d :: S =>
    -- (`lookupF` applied in full at a chain node, and as a predicate only
    -- for the children's list: a partial application is a closure.)
    let b := if (D₀).chain d then
        lookupF here children children_lt cheap leaf leaf_children chain chainChild chain_spec D hD M G
          ((D₀).chainChild d)
      else (D₀).here d && ((D₀).children d).all fun e =>
        lookupF here children children_lt cheap leaf leaf_children chain chainChild chain_spec D hD M G e
    have hb : b = (D₀).holds d := by
      simp only [b]
      split
      next hc => rw [lookupF_eq, (D₀).chain_holds hc]
      next =>
        rw [(D₀).holds_eq d]
        congr 1
        exact List.all_congr rfl fun e => lookupF_eq _ _ _ _ _ _ _ _ _ D hD M G e
    withPtrAddr d (fun u => walkF D hD c (Memo.set (D := D₀) M (key u) d b hb) G S)
      (fun _ _ => Subsingleton.elim _ _)
termination_by S => weightSum S
decreasing_by
  all_goals simp only [weightSum, Item.weight]
  all_goals first
    | omega
    | (have := sizeOf_pos d; omega)
    | (have := children_lt d; rw [(chain_spec d hc).2] at this; simp only [sizeSum] at this; omega)
    | (rw [weightSum_pushEnters]; simp only [weightSum, Item.weight]; have := children_lt d; omega)

end Walk

/-- `walkF`, for `D`, the fallback of its lookups decided by `D'`, which is
`D`. A caller whose `D` is built from values it has at run time (`tyDag t p`)
passes as `D'` a `D` built apart, by a function it does not inline, so that
the `D` the fallback needs is built only when a type is walked (`askWith`),
not shared with the fields that the shallow walk is specialised for, and so
built before it at each lookup. -/
@[inline] def walkWith (D D' : DagProp) (hD : D' = D) (c : CType) (M G : Memo D) (S : List Item) :
    Res D c :=
  walkF D.here D.children D.children_lt D.cheap D.leaf D.leaf_children D.chain D.chainChild D.chain_spec D'
    (by subst hD; rfl) c M G S

/-- `walkF`, for `D`. -/
@[inline] def walk (D : DagProp) (c : CType) (M G : Memo D) (S : List Item) : Res D c :=
  walkWith D D rfl c M G S

/-- `query`, with the fallback `D'` (`walkWith`). -/
@[inline] def queryWith (D D' : DagProp) (hD : D' = D) (q : Cache D) (c : CType) : Res D c :=
  Squash.lift q fun M => walkWith D D' hD c M .empty [.enter c]

/-- `D.holds c`, and the memo with `c` and the nodes below it. -/
@[inline] def query (D : DagProp) (q : Cache D) (c : CType) : Res D c :=
  queryWith D D rfl q c

/-- `query2`, with the fallback `D'` (`walkWith`). -/
@[inline] def query2With (D D' : DagProp) (hD : D' = D) (q g : Cache D) (c : CType) : Res D c :=
  Squash.lift q fun M => Squash.lift g fun G => walkWith D D' hD c M G [.enter c]

/-- `D.holds c`, and the memo `q` with the nodes of `c` that neither `q` nor
`g` has; `g` is only read. For a memo `q` of one part of a program (a
function) over a memo `g` of the whole program, which adding to would copy
(the program's typedefs, issue #245). -/
@[inline] def query2 (D : DagProp) (q g : Cache D) (c : CType) : Res D c :=
  query2With D D rfl q g c

theorem query2_eq (q g : Cache D) (c : CType) : (query2 D q g c).1.1 = D.holds c := (query2 D q g c).2

theorem query_eq (q : Cache D) (c : CType) : (query D q c).1.1 = D.holds c := (query D q c).2

section Shallow
variable (here : CType → Bool) (children : CType → List CType)
  (children_lt : ∀ c, sizeSum (children c) < sizeOf c) (cheap leaf : CType → Bool)
  (leaf_children : ∀ c, leaf c = true → children c = []) (chain : CType → Bool)
  (chainChild : CType → CType)
  (chain_spec : ∀ c, chain c = true → here c = true ∧ children c = [chainChild c])

/-- The `DagProp` of these fields. -/
local notation "D₀" => DagProp.mk here children children_lt cheap leaf leaf_children chain chainChild chain_spec

/-- `D.holds` of `d` and of every type of `S`, when decided within `n` nodes
(counted with repetition), without the memo. A leaf and a `chain` node are
walked without a list of their children, and the node walked is not on the
list. -/
@[specialize] def shallowF : Nat → CType → List CType → Option Bool
  | 0, _, _ => none
  | n + 1, d, S =>
    if !cheap d then none
    else if chain d then shallowF n (chainChild d) S
    else if here d then
      match if leaf d then S else children d ++ S with
      | [] => some true
      | e :: S' => shallowF n e S'
    else some false

theorem shallowF_eq :
    ∀ (n : Nat) (d : CType) (S : List CType) (b : Bool),
      shallowF here children cheap leaf chain chainChild n d S = some b → b = (d :: S).all (D₀).holds
  | 0, _, _, _, h => by simp [shallowF] at h
  | n + 1, d, S, b, h => by
    simp only [shallowF] at h
    split at h
    next => simp at h
    split at h
    next hc =>
      rw [shallowF_eq n _ S b h, List.all_cons, List.all_cons, (D₀).chain_holds hc]
    rw [List.all_cons, (D₀).holds_eq d]
    dsimp only
    split at h
    next hd =>
      have hl : (if leaf d then S else children d ++ S).all (D₀).holds =
          ((children d).all (D₀).holds && S.all (D₀).holds) := by
        split
        next hl => rw [leaf_children d hl]; simp
        next => rw [List.all_append]
      rw [hd, Bool.true_and, ← hl]
      split at h
      next he => simp only [Option.some.injEq] at h; rw [he, ← h]; rfl
      next e S' he => rw [he, shallowF_eq n e S' b h]
    next hd =>
      simp only [Option.some.injEq] at h
      simp [← h, hd]

end Shallow

/-- `D.holds` of every type of `S`, when decided within `n` nodes (counted
with repetition), without the memo (`shallowF`). -/
@[inline] def DagProp.shallow (D : DagProp) (n : Nat) : List CType → Option Bool
  | [] => some true
  | d :: S => shallowF D.here D.children D.cheap D.leaf D.chain D.chainChild n d S

theorem DagProp.shallow_eq (D : DagProp) (n : Nat) :
    ∀ (S : List CType) (b : Bool), D.shallow n S = some b → b = S.all D.holds
  | [], b, h => by simp only [shallow, Option.some.injEq] at h; simp [← h]
  | d :: S, b, h =>
    shallowF_eq D.here D.children D.children_lt D.cheap D.leaf D.leaf_children D.chain D.chainChild
      D.chain_spec n d S b h

/-- `ask`, with the fallback `D'` (`walkWith`), used only when the type is
walked. -/
@[inline] def askWith (D D' : DagProp) (hD : D' = D) (q : Cache D) (c : CType) : Res D c :=
  match h : D.shallow 16 [c] with
  | some b => ⟨(b, q), by simpa using D.shallow_eq 16 [c] b h⟩
  | none => queryWith D D' hD q c

theorem askWith_eq (D' : DagProp) (hD : D' = D) (q : Cache D) (c : CType) :
    (askWith D D' hD q c).1.1 = D.holds c := (askWith D D' hD q c).2

/-- `query`, deciding a type of at most 16 nodes (most types) directly,
without the memo. -/
@[inline] def ask (D : DagProp) (q : Cache D) (c : CType) : Res D c :=
  askWith D D rfl q c

theorem ask_eq (q : Cache D) (c : CType) : (ask D q c).1.1 = D.holds c := (ask D q c).2

/-- `ask2`, with the fallback `D'` (`walkWith`), used only when the type is
walked. -/
@[inline] def ask2With (D D' : DagProp) (hD : D' = D) (q g : Cache D) (c : CType) : Res D c :=
  match h : D.shallow 16 [c] with
  | some b => ⟨(b, q), by simpa using D.shallow_eq 16 [c] b h⟩
  | none => query2With D D' hD q g c

theorem ask2With_eq (D' : DagProp) (hD : D' = D) (q g : Cache D) (c : CType) :
    (ask2With D D' hD q g c).1.1 = D.holds c := (ask2With D D' hD q g c).2

/-- `query2`, deciding a type of at most 16 nodes directly, as `ask`. -/
@[inline] def ask2 (D : DagProp) (q g : Cache D) (c : CType) : Res D c :=
  ask2With D D rfl q g c

theorem ask2_eq (q g : Cache D) (c : CType) : (ask2 D q g c).1.1 = D.holds c := (ask2 D q g c).2

instance (x : Bool) : Subsingleton { b : Bool // b = x } :=
  ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ => by subst ha; subst hb; rfl⟩

/-- A node's property from its children's. -/
theorem DagProp.holds_step (D : DagProp) (c : CType)
    (f : (d : { x // x ∈ D.children c }) → { b : Bool // b = D.holds d.1 }) :
    (D.here c && (D.children c).attach.all fun d => (f d).1) = D.holds c := by
  rw [D.holds_eq c]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]
  constructor
  · intro h d hd
    rw [← (f ⟨d, hd⟩).2]; exact h d hd
  · intro h d hd
    rw [(f ⟨d, hd⟩).2]; exact h d hd

/-- `D.holds c`, through two memos, without adding to them: a node either
has is not walked, and the others are walked as `holds` does. For a memo
kept for many lookups (the checker's, `Ctx.tys`), which `query` would copy
to add to at each lookup, and whose additions would be dropped. -/
def Memo.peek (M N : Memo D) (c : CType) : { b : Bool // b = D.holds c } :=
  withPtrAddr c (fun u =>
    match h : M.1.get (key u) c with
    | some b => ⟨b, M.get_eq h⟩
    | none =>
      match h' : N.1.get (key u) c with
      | some b => ⟨b, N.get_eq h'⟩
      | none => ⟨_, D.holds_step c fun d => Memo.peek M N d.1⟩)
    (fun _ _ => Subsingleton.elim _ _)
termination_by sizeOf c
decreasing_by all_goals exact Nat.lt_of_le_of_lt (le_sizeSum d.2) (D.children_lt c)

/-- How many nodes of a chain (`DagProp.chain`) `Memo.peekS` walks between
two lookups. -/
def peekStride : Nat := 16

section PeekS
variable (here : CType → Bool) (children : CType → List CType)
  (children_lt : ∀ c, sizeSum (children c) < sizeOf c) (cheap leaf : CType → Bool)
  (leaf_children : ∀ c, leaf c = true → children c = []) (chain : CType → Bool)
  (chainChild : CType → CType)
  (chain_spec : ∀ c, chain c = true → here c = true ∧ children c = [chainChild c])

/-- The `DagProp` of these fields. -/
local notation "D₀" => DagProp.mk here children children_lt cheap leaf leaf_children chain chainChild chain_spec

/-- `Memo.peek`, looking the memos up at a node of a chain of nodes with one
component (`DagProp.chain`: pointers, for instance) only every
`peekStride` levels (`k` the levels left before the next lookup), walking
the others directly; every other node is looked up. A lookup, and a node
walked through `children`, cost more than a chain node walked directly: a
chain that the memos do not have (the type of an expression, built for it)
was walked at about twice the cost of the checker's walk before it had
memos (the composite-chains shape of tests/perf/scaling.py: its check phase
1.9 times what it was before #151's memos). A chain that reaches a node the
memos have is walked at most `peekStride` levels past it; a node with
several components (a function type, whose tree may be exponentially
larger than the graph) is always looked up. -/
@[specialize] def peekSF (M N : Memo D₀) (k : Nat) (c : CType) : { b : Bool // b = (D₀).holds c } :=
  match hc : (D₀).chain c, k with
  | true, k + 1 =>
    let r := peekSF M N k ((D₀).chainChild c)
    ⟨r.1, by rw [r.2]; exact ((D₀).chain_holds hc).symm⟩
  | _, _ =>
    withPtrAddr c (fun u =>
      match h : M.1.get (key u) c with
      | some b => ⟨b, M.get_eq h⟩
      | none =>
        match h' : N.1.get (key u) c with
        | some b => ⟨b, N.get_eq h'⟩
        | none => ⟨_, (D₀).holds_step c fun d => peekSF M N (peekStride - 1) d.1⟩)
      (fun _ _ => Subsingleton.elim _ _)
termination_by sizeOf c
decreasing_by
  all_goals first
    | (have := children_lt c; rw [(chain_spec c hc).2] at this; simp only [sizeSum] at this; omega)
    | exact Nat.lt_of_le_of_lt (le_sizeSum d.2) (children_lt c)

end PeekS

/-- `peekSF`, for `D`. -/
@[inline] def Memo.peekS (M N : Memo D) (k : Nat) (c : CType) : { b : Bool // b = D.holds c } :=
  peekSF D.here D.children D.children_lt D.cheap D.leaf D.leaf_children D.chain D.chainChild D.chain_spec
    M N k c

/-- `D.holds c`, through the memos `q` and `r` without adding to them
(`Memo.peekS`); a type of at most 16 nodes directly, as `ask`. -/
@[inline] def peek (D : DagProp) (q r : Cache D) (c : CType) : { b : Bool // b = D.holds c } :=
  match h : D.shallow 16 [c] with
  | some b => ⟨b, by simpa using D.shallow_eq 16 [c] b h⟩
  | none => Squash.lift q fun M => Squash.lift r fun N => M.peekS N 0 c

theorem peek_eq (q r : Cache D) (c : CType) : (peek D q r c).1 = D.holds c := (peek D q r c).2

/-! ### Variably modified types -/

/-- Variably modified types (C11 6.7.6p3): a variable length array type
(`[n]` or `[*]`) in the nested sequence of declarators (arrays, pointers,
function return types, and atomic types). `vmDag.holds` is "not variably
modified": at a node, `vmHere`. -/
def vmHere : CType → Bool
  | .array _ (.variable _) | .array _ .unspecified => false
  | _ => true

def vmChildren : CType → List CType
  | .array q _ | .pointer q => [q.ty]
  | .function f => [f.ret.ty]
  | .atomic b _ _ => [b]
  | _ => []

/-- Not variably modified, node by node (`vmHere`, `vmChildren`). (Inlined,
so that the functions specialised for it call these directly.) -/
@[inline] def vmDag : DagProp where
  here := vmHere
  children := vmChildren
  leaf := isLeaf
  leaf_children c h := by cases c <;> simp_all [isLeaf, vmChildren]
  chain
    | .pointer _ => true
    | _ => false
  chainChild
    | .pointer q => q.ty
    | c => c
  chain_spec c h := by
    cases c <;> simp_all [vmHere, vmChildren]
  children_lt c := by
    rcases c with _ | _ | _ | _ | _ | ⟨⟨t, _, _⟩⟩ | ⟨⟨t, _, _⟩, _⟩ | ⟨⟨⟨t, _, _⟩, _, _, _⟩⟩ | _ | _ | _
    all_goals simp [vmChildren, sizeSum, QualType.ty, FunType.ret] <;> omega

theorem vmDag_here : vmDag.here = vmHere := rfl
theorem vmDag_children : vmDag.children = vmChildren := rfl

/-! ### Equality of shared types

`TypeIntern.typeEq` takes a pointer-equality shortcut at every level, so it
is fast on two types that share their components, but two equal types built
separately share nothing: on a chain of typedefs of function types, each
taking and returning the one before, it compares the same two nodes once
per path to them, exponentially many times. `eqDag` remembers the pairs of
nodes with components it has found equal, by their addresses (`EqMemo`):
every pair of function types, which may reach a node along several paths,
and one in 8 of the pointer, array and atomic types (`sampled`: a pointer
chain named by a typedef that every parameter of a function uses is
reached along as many paths as there are parameters), these with one slot
per node of the first type (`memoEq`). A comparison stops at the first
difference; the equal pairs are remembered, and so are the different pairs,
under the same keys (two equally deep chains that differ only at their
ends are then walked down once, not once per level compared, and so are
two chains of function types that differ only at their ends). The memo is passed
on linearly, and may be kept from one comparison to the next (`eqQM`, as
the JSON encoder does); `typeEqDag` starts from an empty one. Small types
are compared directly within a budget of nodes (`budQ`), which costs less
than the memo. -/

/-- Pairs of unqualified types found equal, by the pair of their addresses
(`key`; one pair of nodes per key); and pairs found different (`ne`), under
the same keys (one slot per sampled pointer, array or atomic type of the
first, by its address and `0`, see `memoEq`). -/
structure EqMemo where
  m : Std.HashMap (UInt64 × UInt64) (CType × CType)
  ok : ∀ (k : UInt64 × UInt64) (e : CType × CType), m[k]? = some e → e.1 = e.2
  ne : Std.HashMap (UInt64 × UInt64) (CType × CType) := {}
  neOk : ∀ (k : UInt64 × UInt64) (e : CType × CType), ne[k]? = some e → e.1 ≠ e.2 := by
    intro k e he; simp at he

def EqMemo.empty : EqMemo := ⟨{}, fun k e he => by simp at he, {}, fun k e he => by simp at he⟩

/-- Record that `a` and `b`, at addresses `k`, are equal. -/
def EqMemo.set (M : EqMemo) (k : UInt64 × UInt64) (a b : CType) (h : a = b) : EqMemo :=
  { M with
    m := M.m.insert k (a, b)
    ok := fun k' e he => by
      simp only [Std.HashMap.getElem?_insert] at he
      split at he
      next => simp only [Option.some.injEq] at he; rw [← he]; exact h
      next => exact M.ok k' e he }

/-- Record that `a` and `b`, under key `k`, are different. -/
def EqMemo.setNe (M : EqMemo) (k : UInt64 × UInt64) (a b : CType) (h : a ≠ b) : EqMemo :=
  { M with
    ne := M.ne.insert k (a, b)
    neOk := fun k' e he => by
      simp only [Std.HashMap.getElem?_insert] at he
      split at he
      next => simp only [Option.some.injEq] at he; rw [← he]; exact h
      next => exact M.neOk k' e he }

/-- Whether `M` records `a` and `b` as equal under key `k`. The entry
there is checked to be `a` and `b` with the pointer-equality shortcut,
which holds at once: an entry is recorded under the key of its own
addresses, and the memo keeps its nodes alive. -/
def EqMemo.has (M : EqMemo) (k : UInt64 × UInt64) (a b : CType) : Bool :=
  match M.m[k]? with
  | some e => TypeIntern.typeEqC e.1 a && TypeIntern.typeEqC e.2 b
  | none => false

theorem EqMemo.has_eq {M : EqMemo} {k : UInt64 × UInt64} {a b : CType}
    (h : M.has k a b = true) : a = b := by
  simp only [EqMemo.has] at h
  split at h
  next e he =>
    simp only [Bool.and_eq_true, TypeIntern.typeEqC_iff] at h
    rw [← h.1, ← h.2]; exact M.ok k e he
  next => simp at h

/-- What a comparison of `a` and `b` returns: whether they are equal, and
the memo. Any two are equal (`Subsingleton`), so that the result does not
depend on the addresses of the types. -/
abbrev EqRes {α : Type} (a b : α) := { r : Bool × Squash EqMemo // r.1 = true ↔ a = b }

instance {α : Type} (a b : α) : Subsingleton (EqRes a b) :=
  ⟨fun ⟨⟨x, m⟩, hx⟩ ⟨⟨y, m'⟩, hy⟩ => by
    have : x = y := by
      cases x <;> cases y <;> simp_all
    subst this
    cases Subsingleton.elim m m'
    rfl⟩

/-- A comparison that found `a` and `b` different. -/
@[inline] def EqRes.no {α : Type} {a b : α} (M : Squash EqMemo) (h : a ≠ b) : EqRes a b :=
  ⟨(false, M), by simp [h]⟩

/-- A comparison result, carried to `c` and `d` that are equal exactly when
`a` and `b` are. -/
@[inline] def EqRes.map {α β : Type} {a b : α} {c d : β} (r : EqRes a b) (h : a = b ↔ c = d) :
    EqRes c d :=
  ⟨r.1, r.2.trans h⟩

/-- Pointwise comparison of two lists of types, each pair by `f`. The memo
is passed on linearly, on a mismatch too, so that no older version of it
stays alive and each insertion updates it in place. -/
def eqList (f : Squash EqMemo → (a b : QualType) → EqRes a b) (M : Squash EqMemo) :
    (l l' : List QualType) → EqRes l l'
  | [], [] => ⟨(true, M), by simp⟩
  | x :: xs, y :: ys =>
    let r := f M x y
    if h : r.1.1 = true then
      (eqList f r.1.2 xs ys).map (by rw [List.cons.injEq, r.2.1 h]; simp)
    else EqRes.no r.1.2 (by intro he; simp only [List.cons.injEq] at he; exact h (r.2.2 he.1))
  | [], _ :: _ => EqRes.no M (by simp)
  | _ :: _, [] => EqRes.no M (by simp)

/-- The result of a comparison within a budget of nodes: equal (with the
budget left), different, or out of budget. -/
inductive Bud where
  | eq (n : Nat)
  | ne
  | out

/-- `r` is a correct answer to whether `P` holds. -/
def Bud.ok (r : Bud) (P : Prop) : Prop := (∀ m, r = .eq m → P) ∧ (r = .ne → ¬P)

mutual
/-- Structural equality of two types, visiting at most `n` nodes of the
first (with repetition): a bounded amount of work, which stops at the
first difference. -/
def budC : CType → CType → Nat → Bud
  | _, _, 0 => .out
  | .void, .void, n + 1 | .nullptr, .nullptr, n + 1 => .eq n
  | .int a, .int b, n + 1 => if a = b then .eq n else .ne
  | .enum a, .enum b, n + 1 => if a = b then .eq n else .ne
  | .float a, .float b, n + 1 => if a = b then .eq n else .ne
  | .complex a, .complex b, n + 1 => if a = b then .eq n else .ne
  | .composite a, .composite b, n + 1 => if a = b then .eq n else .ne
  | .pointer a, .pointer b, n + 1 => budQ a b n
  | .array a l, .array b l', n + 1 => if l = l' then budQ a b n else .ne
  | .function f, .function g, n + 1 => budF f g n
  | .atomic a s x, .atomic b s' y, n + 1 => if s = s' ∧ x = y then budC a b n else .ne
  | .void, _, _ + 1 | .nullptr, _, _ + 1 | .int _, _, _ + 1 | .enum _, _, _ + 1
  | .float _, _, _ + 1 | .complex _, _, _ + 1 | .composite _, _, _ + 1 | .pointer _, _, _ + 1
  | .array .., _, _ + 1 | .function _, _, _ + 1 | .atomic .., _, _ + 1 => .ne
termination_by structural a => a
def budQ : QualType → QualType → Nat → Bud
  | .mk t q w, .mk t' q' w', n => if q = q' ∧ w = w' then budC t t' n else .ne
termination_by structural a => a
def budF : FunType → FunType → Nat → Bud
  | .mk r ps v p, .mk r' ps' v' p', n =>
    if v = v' ∧ p = p' then
      match budQ r r' n with
      | .eq m => budL ps ps' m
      | o => o
    else .ne
termination_by structural a => a
def budL : List QualType → List QualType → Nat → Bud
  | [], [], n => .eq n
  | a :: as, b :: bs, n =>
    match budQ a b n with
    | .eq m => budL as bs m
    | o => o
  | [], _ :: _, _ | _ :: _, [], _ => .ne
termination_by structural a => a
end

theorem Bud.ok_eq {P : Prop} (h : P) (n : Nat) : (Bud.eq n).ok P :=
  ⟨fun _ _ => h, fun h' => (by cases h')⟩
theorem Bud.ok_ne {P : Prop} (h : ¬P) : Bud.ne.ok P :=
  ⟨fun _ h' => (by cases h'), fun _ => h⟩
theorem Bud.ok_out (P : Prop) : Bud.out.ok P :=
  ⟨fun _ h' => (by cases h'), fun h' => (by cases h')⟩
theorem Bud.ok_iff {r : Bud} {P Q : Prop} (h : r.ok P) (hpq : P ↔ Q) : r.ok Q :=
  ⟨fun m hm => hpq.1 (h.1 m hm), fun hr hq => h.2 hr (hpq.2 hq)⟩

/-- Comparing `x` and `y`, then the rest (`k`) with the budget left: the
answer for `x = y ∧ Q`. -/
theorem Bud.ok_then {P Q : Prop} {r : Bud} (h : r.ok P) {k : Nat → Bud} (hk : ∀ m, (k m).ok Q) :
    (match r with | .eq m => k m | o => o).ok (P ∧ Q) := by
  match r, h with
  | .eq m, h => exact ⟨fun m' hm => ⟨h.1 m rfl, (hk m).1 m' hm⟩, fun hn hpq => (hk m).2 hn hpq.2⟩
  | .ne, h => exact ⟨fun _ h' => (by cases h'), fun _ hpq => h.2 rfl hpq.1⟩
  | .out, _ => exact ⟨fun _ h' => (by cases h'), fun h' => (by cases h')⟩

mutual
theorem budC_ok : ∀ (a b : CType) (n : Nat), (budC a b n).ok (a = b)
  | a, b, 0 => by cases a <;> exact Bud.ok_out _
  | .void, b, n + 1 | .nullptr, b, n + 1 => by
    cases b <;> simp only [budC] <;> first | exact Bud.ok_eq rfl _ | exact Bud.ok_eq trivial _ | exact Bud.ok_ne (by simp)
  | .int x, b, n + 1 | .enum x, b, n + 1 | .float x, b, n + 1 | .complex x, b, n + 1
  | .composite x, b, n + 1 => by
    cases b <;> simp only [budC] <;> first
      | (split
         · exact Bud.ok_eq (by simp_all) _
         · exact Bud.ok_ne (by simp_all))
      | exact Bud.ok_ne (by simp)
  | .pointer x, b, n + 1 => by
    cases b <;> simp only [budC] <;> first
      | exact Bud.ok_iff (budQ_ok _ _ _) (by simp)
      | exact Bud.ok_ne (by simp)
  | .array x l, b, n + 1 => by
    cases b <;> simp only [budC] <;> first
      | (split
         · exact Bud.ok_iff (budQ_ok _ _ _) (by simp_all)
         · exact Bud.ok_ne (by simp_all))
      | exact Bud.ok_ne (by simp)
  | .function f, b, n + 1 => by
    cases b <;> simp only [budC] <;> first
      | exact Bud.ok_iff (budF_ok _ _ _) (by simp)
      | exact Bud.ok_ne (by simp)
  | .atomic x s y, b, n + 1 => by
    cases b <;> simp only [budC] <;> first
      | (split
         · exact Bud.ok_iff (budC_ok _ _ _) (by simp_all)
         · exact Bud.ok_ne (by simp_all))
      | exact Bud.ok_ne (by simp)
termination_by structural a => a
theorem budQ_ok : ∀ (a b : QualType) (n : Nat), (budQ a b n).ok (a = b)
  | .mk t q w, .mk t' q' w', n => by
    simp only [budQ]
    split
    · exact Bud.ok_iff (budC_ok _ _ _) (by simp_all)
    · exact Bud.ok_ne (by simp_all)
termination_by structural a => a
theorem budF_ok : ∀ (a b : FunType) (n : Nat), (budF a b n).ok (a = b)
  | .mk r ps v p, .mk r' ps' v' p', n => by
    simp only [budF]
    split
    · exact Bud.ok_iff (Bud.ok_then (budQ_ok r r' n) (fun m => budL_ok ps ps' m)) (by simp_all)
    · exact Bud.ok_ne (by simp_all)
termination_by structural a => a
theorem budL_ok : ∀ (a b : List QualType) (n : Nat), (budL a b n).ok (a = b)
  | [], [], n => by simp only [budL]; exact Bud.ok_eq trivial _
  | x :: xs, y :: ys, n => by
    simp only [budL]
    exact Bud.ok_iff (Bud.ok_then (budQ_ok x y n) (fun m => budL_ok xs ys m)) (by simp)
  | [], _ :: _, n | _ :: _, [], n => by simp only [budL]; exact Bud.ok_ne (by simp)
termination_by structural a => a
end

/-- Whether a node at address `u` without branches (a pointer, array or
atomic type) goes through the memo: one in 8, chosen by a hash of its
address, so that a walk down a chain met before, from wherever it enters
it, finds a recorded pair within a few levels, while a chain met once costs
few insertions. -/
@[inline] def sampled (u : USize) : Bool := mixHash (key u) 0x9e3779b97f4a7c15 &&& 7 == 0

/-- Equality of `c` and `d`, through the memo when `always` holds or `c` is
`sampled`: at once when the memo records the pair (by their addresses),
otherwise by `k`, and then recorded, equal or not. The memo is passed
on linearly.

A pair of function types (`always`) is recorded under the pair of their
addresses: a pair found different too, so that a comparison of two chains
of function types that differ only at their innermost levels (the types of a chain
of `__typeof__` function pointers, which the JSON encoder's cache compares
with each other, issue #611) stops at the pair below it that an earlier
comparison recorded. A sampled pointer, array or atomic type `c` has one slot, under
its own address: the pair recorded last. `c` is the first type compared,
the JSON encoder's cached one, so the slots are bounded by the cached
types' nodes, however many types built separately are compared with them
(each conditional of the perf shape `composite-chains` has a type equal to
a cached one but built separately, and recording each such pair under both
addresses grew the memo by n/8 pairs per lookup, which no later lookup
found); a later lookup that reaches the same two nodes, from whatever
root, finds them within a few levels (`shared-tails`). Losing a slot to
another pair only costs walking the chain to the next recorded pair:
nodes reached along several paths are below function types, whose pairs
are recorded exactly. A slot is taken only when it holds `c` and `d`
themselves (their addresses), so that the check is the pointer-equality
shortcut of `typeEqC`, not a structural comparison. -/
@[inline] def memoEq (M : Squash EqMemo) (c d : CType) (always : Bool)
    (k : Squash EqMemo → EqRes c d) : EqRes c d :=
  Squash.lift M fun Mm =>
    withPtrAddr c (fun uc =>
      if always || sampled uc then
        withPtrAddr d (fun ud =>
          let key := (key uc, if always then key ud else 0)
          let miss : Unit → EqRes c d := fun _ =>
            let r := k (Squash.mk Mm)
            if h : r.1.1 = true then
              Squash.lift r.1.2 fun Mr =>
                ⟨(true, Squash.mk (Mr.set key c d (r.2.1 h))), by simp [r.2.1 h]⟩
            else
              -- A difference is kept too: in a sampled node's slot (issue
              -- #259's review: two chains that differ only at their ends,
              -- each level of one compared with the other's, walked down to
              -- the difference each time), and for a pair of function types
              -- under the pair of their addresses (issue #611: a chain of
              -- `__typeof__` function pointers, each type a pointer to a
              -- function taking and returning the one before, whose types
              -- the JSON encoder's cache compares with the up to
              -- `typeCacheCap` before them, each comparison walking down
              -- to the chain's start).
              Squash.lift r.1.2 fun Mr =>
                have hne : c ≠ d := fun he => h (r.2.2 he)
                ⟨(false, Squash.mk (Mr.setNe key c d hne)), by simp [hne]⟩
          -- A difference recorded under the key.
          let neHit : Unit → EqRes c d := fun _ =>
            match hn : Mm.ne[key]? with
            | some e =>
              withPtrAddr e.1 (fun u1 => withPtrAddr e.2 (fun u2 =>
                if u1 = uc ∧ u2 = ud then
                  if hm : (TypeIntern.typeEqC e.1 c && TypeIntern.typeEqC e.2 d) = true then
                    ⟨(false, Squash.mk Mm), by
                      simp only [Bool.and_eq_true, TypeIntern.typeEqC_iff] at hm
                      have := Mm.neOk key e hn
                      rw [hm.1, hm.2] at this
                      simp [this]⟩
                  else miss ()
                else miss ())
                (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
            | none => miss ()
          match he : Mm.m[key]? with
          | some e =>
            withPtrAddr e.1 (fun u1 => withPtrAddr e.2 (fun u2 =>
              if u1 = uc ∧ u2 = ud then
                if hm : (TypeIntern.typeEqC e.1 c && TypeIntern.typeEqC e.2 d) = true then
                  ⟨(true, Squash.mk Mm), by
                    simp only [Bool.and_eq_true, TypeIntern.typeEqC_iff] at hm
                    simp only [true_iff]; rw [← hm.1, ← hm.2]; exact Mm.ok key e he⟩
                else neHit ()
              else neHit ())
              (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
          | none => neHit ())
          (fun _ _ => Subsingleton.elim _ _)
      else k (Squash.mk Mm)) (fun _ _ => Subsingleton.elim _ _)

theorem qualType_ext {a b : QualType} (h : a.ty = b.ty ∧ a.quals = b.quals ∧ a.written = b.written) :
    a = b := by
  obtain ⟨t, q, w⟩ := a
  obtain ⟨t', q', w'⟩ := b
  simp_all [QualType.ty, QualType.quals, QualType.written]

/-- Equality of the components `a` and `b` of two function types: at once
when their unqualified types are the same value in memory, then through
the memo (a component pair met before: the return type and the
parameters of a function type are often the same typedef), then directly
within a budget of 16 nodes (`budQ`: most types are small, and recording
them would cost more), and otherwise by `f`, recorded when equal. -/
@[inline] def withBud (f : Squash EqMemo → (a b : QualType) → EqRes a b) (M : Squash EqMemo)
    (a b : QualType) : EqRes a b :=
  Squash.lift M fun Mm =>
    withPtrAddr a.ty (fun ua => withPtrAddr b.ty (fun ub =>
      let k := (key ua, key ub)
      if ua = ub then
        -- The same unqualified type (where `typeEqC` returns at once).
        if hqw : a.quals = b.quals ∧ a.written = b.written then
          ⟨(TypeIntern.typeEqC a.ty b.ty, Squash.mk Mm), by
            rw [TypeIntern.typeEqC_iff]
            exact ⟨fun h => qualType_ext ⟨h, hqw⟩, fun h => h ▸ rfl⟩⟩
        else EqRes.no (Squash.mk Mm) (by intro he; exact hqw ⟨he ▸ rfl, he ▸ rfl⟩)
      else if hm : Mm.has k a.ty b.ty = true ∧ a.quals = b.quals ∧ a.written = b.written then
        ⟨(true, Squash.mk Mm), by simp [qualType_ext ⟨EqMemo.has_eq hm.1, hm.2⟩]⟩
      else
        match hb : budQ a b 16 with
        | .eq _ => ⟨(true, Squash.mk Mm), by simpa using (budQ_ok a b 16).1 _ hb⟩
        | .ne => ⟨(false, Squash.mk Mm), by simpa using (budQ_ok a b 16).2 hb⟩
        | .out =>
          let r := f (Squash.mk Mm) a b
          if h : r.1.1 = true then
            Squash.lift r.1.2 fun Mr =>
              ⟨(true, Squash.mk (Mr.set k a.ty b.ty (by rw [r.2.1 h]))), by simp [r.2.1 h]⟩
          else r)
      (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-- Equality of two types, at most `n` levels deep through the memo (and
`TypeIntern.typeEq` below them): at once when they are the same value in
memory (where `typeEq` returns at once), and otherwise level by level, each
pair of unqualified types with components through the memo (`memoEq`), so
that a pair of nodes reached along many paths is compared once. -/
def eqDag : Nat → Squash EqMemo → (a b : QualType) → EqRes a b
  | 0, M, a, b => ⟨(TypeIntern.typeEq a b, M), TypeIntern.typeEq_iff⟩
  | n + 1, M, a, b =>
    withPtrAddr a (fun ua => withPtrAddr b (fun ub =>
      if ua = ub then ⟨(TypeIntern.typeEq a b, M), TypeIntern.typeEq_iff⟩
      else
        match a, b with
        | .mk t q w, .mk t' q' w' =>
          if hqw : q = q' ∧ w = w' then
            (eqDagC n M t t').map (by rw [QualType.mk.injEq, hqw.1, hqw.2]; simp)
          else EqRes.no M (by
            intro he; simp only [QualType.mk.injEq] at he; exact hqw ⟨he.2.1, he.2.2⟩))
      (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
where
  /-- Equality of two unqualified types: directly when `a` has no
  components or when they are the same value in memory (where `typeEqC`
  returns at once: a typedef's type in two types that each qualify it
  anew, as the adjusted parameters of many prototypes do, issue #245),
  otherwise through the memo (`memoEq`: every function type, which may
  reach a node along several paths, and one in 8 of the others,
  `sampled`) and `eqDagS`. -/
  eqDagC (n : Nat) (M : Squash EqMemo) (a b : CType) : EqRes a b :=
    if isLeaf a then ⟨(TypeIntern.typeEqC a b, M), TypeIntern.typeEqC_iff⟩
    else withPtrAddr a (fun ua => withPtrAddr b (fun ub =>
      if ua = ub then ⟨(TypeIntern.typeEqC a b, M), TypeIntern.typeEqC_iff⟩
      else memoEq M a b (a matches .function _) fun M => eqDagS n M a b)
      (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  /-- Equality of two unqualified types, their components by `eqDag n`. -/
  eqDagS (n : Nat) (M : Squash EqMemo) : (a b : CType) → EqRes a b
    | .pointer x, .pointer y => (eqDag n M x y).map (by simp)
    | .array x l, .array y l' =>
      if hl : l = l' then (eqDag n M x y).map (by simp [hl])
      else EqRes.no M (by simp [hl])
    | .function (.mk r ps v p), .function (.mk r' ps' v' p') =>
      if hvp : v = v' ∧ p = p' then
        -- The components of a function type, which may be many small
        -- types, within a budget first (`withBud`); not those of the other
        -- types, whose chains would spend it at every level.
        let rr := withBud (eqDag n) M r r'
        if hr : rr.1.1 = true then
          (eqList (withBud (eqDag n)) rr.1.2 ps ps').map (by
            rw [rr.2.1 hr, hvp.1, hvp.2]; simp)
        else EqRes.no rr.1.2 (by
          intro he; simp only [CType.function.injEq, FunType.mk.injEq] at he
          exact hr (rr.2.2 he.1))
      else EqRes.no M (by
        intro he; simp only [CType.function.injEq, FunType.mk.injEq] at he
        exact hvp ⟨he.2.2.1, he.2.2.2⟩)
    | .atomic x s a, .atomic y s' a' =>
      if hs : s = s' ∧ a = a' then
        (eqDag n M (.ofType x) (.ofType y)).map (by obtain ⟨rfl, rfl⟩ := hs; simp [QualType.ofType])
      else EqRes.no M (by intro he; simp only [CType.atomic.injEq] at he; exact hs ⟨he.2.1, he.2.2⟩)
    | a, b => ⟨(TypeIntern.typeEqC a b, M), TypeIntern.typeEqC_iff⟩

/-- How many levels `typeEqDag` compares through its memo. -/
def eqDagDepth : Nat := 1 <<< 24

/-- Type equality (`typeEqDag_iff`), each pair of nodes with components
compared at most once (`eqDag`): linear time in the nodes of two types
built separately from shared components, whose trees may be exponentially
larger. -/
def typeEqDag (a b : QualType) : Bool :=
  -- Within a budget first (as `withBud`, allocating nothing): most types
  -- are small.
  match budQ a b 16 with
  | .eq _ => true
  | .ne => false
  | .out => (eqDag eqDagDepth (Squash.mk EqMemo.empty) a b).1.1

theorem typeEqDag_iff {a b : QualType} : typeEqDag a b = true ↔ a = b := by
  unfold typeEqDag
  split
  next hb => simpa using (budQ_ok a b 16).1 _ hb
  next hb => simpa using (budQ_ok a b 16).2 hb
  next => exact (eqDag eqDagDepth (Squash.mk EqMemo.empty) a b).2

theorem typeEqDag_refl (a : QualType) : typeEqDag a a = true := typeEqDag_iff.2 rfl

/-- `typeEqDag` through a memo `M` kept from earlier comparisons (and
returned with what this one adds): a program's types compared again and
again (each typedef of a block's chain with the one of the block before)
then cost one step per pair already met. -/
def eqQM (M : Squash EqMemo) (a b : QualType) : EqRes a b :=
  -- A function type component by component (`eqDag.eqDagS`, each
  -- component through `withBud`, which sees a component that is the same
  -- value in memory, as a budget does not); another type level by level
  -- (`eqDag`, which also sees them).
  if a.ty matches .function _ then
    if hqw : a.quals = b.quals ∧ a.written = b.written then
      -- At once when the function types are the same value in memory (a
      -- typedef's, qualified anew in each of two types, issue #245).
      withPtrAddr a.ty (fun ua => withPtrAddr b.ty (fun ub =>
        if ua = ub then
          ⟨(TypeIntern.typeEqC a.ty b.ty, M), by
            rw [TypeIntern.typeEqC_iff]
            exact ⟨fun h => qualType_ext ⟨h, hqw⟩, fun h => h ▸ rfl⟩⟩
        else
          (eqDag.eqDagS eqDagDepth M a.ty b.ty).map
            ⟨fun h => qualType_ext ⟨h, hqw⟩, fun h => h ▸ rfl⟩)
        (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
    else EqRes.no M (by intro he; exact hqw ⟨he ▸ rfl, he ▸ rfl⟩)
  else eqDag eqDagDepth M a b

/-- Equal at once when `a` and `b` are the same value in memory (where
`TypeIntern.typeEq` returns at once), otherwise `k`. -/
@[inline] def ptrFirst (M : Squash EqMemo) (a b : QualType) (k : Unit → EqRes a b) : EqRes a b :=
  withPtrAddr a (fun ua => withPtrAddr b (fun ub =>
    if ua = ub then ⟨(TypeIntern.typeEq a b, M), TypeIntern.typeEq_iff⟩ else k ())
    (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-! ### Chains of array types

A chain of typedefs of array types, each an array of the one before
(`typedef int A0[1]; typedef A0 A1[1]; ...`), makes each type as deep as
the chain, so that the elaborator's layout of a type (`Elab.typeLayout`)
and its check of `restrict` (`Elab.checkRestrict`), which walk the chain,
take time quadratic in it (issue #239). `chainInfo` is what they need of a
chain: its leaf, the product of its lengths and the largest alignment of
its elements, and its first `restrict`-qualified element. The elaborator
records it for each array type it forms (`ChainMemo`, keyed by address as
the memos above), from its element's, and looks it up there: a type met
again costs one step, not one per level. -/

/-- What `Elab.typeLayout` and `Elab.checkRestrict` need of a chain of
array types: the type below its fixed-length arrays (`leaf`), the product
of their lengths, up to `chainMultCap` (`mult`), and the largest alignment
of their element types (`align`), and the first element type, through
arrays of any length, with `restrict` (`restrictElem`); and, for
`Elab.qualifyShared`, the qualifiers of the element type below every array
(`elemQuals`) and whether an element type along the chain that is itself
an array type has a C qualifier (`innerQuals`). -/
structure ChainInfo where
  leaf : CType
  mult : Nat
  align : Nat
  restrictElem : Option QualType
  elemQuals : Quals
  innerQuals : Bool

/-- The bound at which `ChainInfo.mult` stops growing. The product of the
lengths of a chain whose leaf has a nonzero size is at most the target's
largest object size (below `2 ^ 63`: the declarator checks it,
`decl.array-too-large`), times `2 ^ 62` for the array of unbounded length
an initialiser of unknown length is resolved against
(`initArrayLength`): below this bound, so exact. Only a chain over a type
of size zero (a GNU empty structure) has a larger product, which its size
multiplies by zero; without the bound, each level of such a chain would
keep a product a word longer than the one before (quadratic memory in the
chain, the review of the fix for issue #239). -/
def chainMultCap : Nat := 2 ^ 128

/-- The `ChainInfo` of `.array e len`, from that of `e.ty`. -/
@[inline] def ChainInfo.step (c : CType) (e : QualType) (len : ArrayLen) (i : ChainInfo) : ChainInfo :=
  { leaf := if len matches .fixed _ then i.leaf else c
    mult := match len with | .fixed n => min (n * i.mult) chainMultCap | _ => 1
    align := if len matches .fixed _ then max e.quals.align i.align else 0
    restrictElem := if e.quals.restrict then some e else i.restrictElem
    elemQuals := if e.ty matches .array .. then i.elemQuals else e.quals
    innerQuals := e.ty matches .array .. && (!e.quals.isNone || i.innerQuals) }

/-- The `ChainInfo` of a type, walking it. -/
def chainInfo : CType → ChainInfo
  | .array (.mk t q w) len => ChainInfo.step (.array (.mk t q w) len) (.mk t q w) len (chainInfo t)
  | c => { leaf := c, mult := 1, align := 0, restrictElem := none, elemQuals := {}, innerQuals := false }

theorem chainInfo_array (e : QualType) (len : ArrayLen) :
    chainInfo (.array e len) = ChainInfo.step (.array e len) e len (chainInfo e.ty) := by
  obtain ⟨t, q, w⟩ := e
  simp only [chainInfo, QualType.ty]

/-- Array types and their `chainInfo`, by key (their address). -/
def ChainMemo :=
  { M : Std.HashMap UInt64 (CType × ChainInfo) //
    ∀ (k : UInt64) (e : CType × ChainInfo), M[k]? = some e → e.2 = chainInfo e.1 }

def ChainMemo.empty : ChainMemo := ⟨{}, fun k e he => by simp at he⟩

instance : Inhabited (Squash ChainMemo) := ⟨Squash.mk .empty⟩

/-- The recorded `chainInfo` of `c` under key `k`. -/
def ChainMemo.get (M : ChainMemo) (k : UInt64) (c : CType) : { i : ChainInfo // i = chainInfo c } :=
  match h : M.1[k]? with
  | some e => if hs : same e.1 c then ⟨e.2, by rw [M.2 k e h, same_eq hs]⟩ else ⟨chainInfo c, rfl⟩
  | none => ⟨chainInfo c, rfl⟩

/-- Whether `c` is recorded under key `k`. -/
def ChainMemo.has (M : ChainMemo) (k : UInt64) (c : CType) : Bool :=
  match M.1[k]? with
  | some e => same e.1 c
  | none => false

instance (c : CType) : Subsingleton { i : ChainInfo // i = chainInfo c } :=
  ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ => by subst ha; subst hb; rfl⟩

/-- `chainInfo c`: through the memo when `c` is an array type there, and
otherwise walking `c` (at once when it is not an array type). -/
def chainOf (q : Squash ChainMemo) (c : CType) : ChainInfo :=
  match c with
  | .array .. => (chainOfArray q c).1
  | c => chainInfo c
where
  chainOfArray (q : Squash ChainMemo) (c : CType) : { i : ChainInfo // i = chainInfo c } :=
    Squash.lift q fun M => withPtrAddr c (fun u => M.get (key u) c) (fun _ _ => Subsingleton.elim _ _)

theorem chainOf_eq (q : Squash ChainMemo) (c : CType) : chainOf q c = chainInfo c := by
  unfold chainOf
  split
  next => exact (chainOf.chainOfArray q _).2
  next => rfl

/-- Record the array type `c`, `.array e len`, from the memo's
`chainInfo` of `e.ty`: constant time when `e.ty` is not an array type or is
recorded. -/
def ChainMemo.record (q : Squash ChainMemo) (e : QualType) (len : ArrayLen) (c : CType)
    (hc : c = .array e len) : Squash ChainMemo :=
  let i := ChainInfo.step c e len (chainOf q e.ty)
  have hi : i = chainInfo c := by simp only [i, hc, chainInfo_array, chainOf_eq]
  Squash.lift q fun M => withPtrAddr c (fun u =>
    if M.has (key u) c then Squash.mk M
    else Squash.mk ⟨M.1.insert (key u) (c, i), fun k x hx => by
      simp only [Std.HashMap.getElem?_insert] at hx
      split at hx
      next => simp only [Option.some.injEq] at hx; rw [← hx]; exact hi
      next => exact M.2 k x hx⟩)
    (fun _ _ => Subsingleton.elim _ _)

end LeanCFrontend.Ast.TypeMemo
