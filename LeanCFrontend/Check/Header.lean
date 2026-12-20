/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Check.Extends
import LeanCFrontend.Ast.Tail

/-!
# Units on a header program, by construction (issue #409)

A unit that includes a header is frozen as `H.extend T` (`Ast.Program.extend`):
the header program `H`, a constant of its own, and the unit's tail `T`, its
own declarations. Then `H ≤ H.extend T` holds by construction
(`extends_extend`), given only conditions on the tail, and `WellTyped` of
the unit (`wellTyped_extend`) follows from

* `HeaderOK t H S`, proved once for the header: `WellTyped t H` (in parts,
  `Check.Parts`), and that `S` is the *summary* of `H`
  (`HeaderSummary.of H`), the sets of `H`'s symbols and names as search
  trees (`HTree`) frozen with `H`, so that the facts that relate the
  tail to `H` are decided by looking the tail's names up in them, without
  walking `H`;
* `checkTail t S H T`: the facts about the program as a whole
  (`WellTyped` but for the judgements of the objects and functions) that
  concern the tail, and the cross-facts against `H`, decided over the
  tail and `S` only;
* the judgements of the tail's objects and functions, in chunks
  (`tailGlobalsFrom_step` and so on).

The facts of `WellTyped (H.extend T)` split as follows:
* the target, the composites, the enums and their acyclicity are `H`'s;
* the symbols are unique: `H`'s are, the tail's are, and none of the
  tail's is `H`'s (`S.hasSymbol`);
* the string literals, typedefs and file-scope `asm`s: `H`'s, and the
  tail's;
* the other names of the symbols are distinct (`H`'s, the tail's, and none
  of the tail's is `H`'s: `S.sharedNames`); each of `H`'s is still not
  an entry's name (no entry name of the tail is one of `S.sharedNames`),
  and each of the tail's names an entry's symbol (the tail's or one of
  `S.globals`, `S.functions`) and is not an entry's name (the tail's or
  one of `S.entryNames`);
* each object of variably modified type is declared by one `vmStatic`
  statement: `H`'s by one of `H`'s bodies (`WellTyped t H`) and none of
  the tail's (no tail statement declares one of `S.globals`), the tail's
  by one of the tail's bodies and none of `H`'s (`H`'s statements declare
  `H`'s objects only, `HeaderOK.vmStatics`, and the tail's symbols are not
  `H`'s);
* the judgements of `H`'s objects and functions carry over
  (`GlobalWT.extend`, `FunctionWT.extend`), the objects' where the tail
  adds no named constant (`checkTailConsts`; otherwise
  `wellTyped_extend_of_globals` takes `H`'s objects proved again in the
  unit).
-/

namespace LeanCFrontend

/-! ## Sets of names as frozen search trees -/

namespace HTree

/-- The set of the strings of `l`, as the kernel's `KSet.ofList` builds it. -/
def ofList (l : List String) : HTree Unit := l.foldl (fun t k => t.ins k ()) .nil

/-- Membership. -/
def mem (t : HTree Unit) (k : String) : Bool := (t.find k).isSome

theorem find_foldl (l : List String) (t : HTree Unit) (k : String) :
    (l.foldl (fun t k => t.ins k ()) t).find k = if k ∈ l then some () else t.find k := by
  induction l generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, find_ins]
    by_cases h : k ∈ xs
    · simp [h]
    · by_cases hx : x = k
      · subst hx; simp
      · have : (x == k) = false := by simpa using hx
        simp [h, this, Ne.symm hx]

@[simp] theorem mem_ofList (l : List String) (k : String) : (ofList l).mem k = true ↔ k ∈ l := by
  unfold mem ofList
  rw [find_foldl]
  by_cases h : k ∈ l <;> simp [h]

/-- The equality of two buckets: the names by `strEqK`, the values by
`eqv`. -/
def bucketBeq {β : Type} (eqv : β → β → Bool) : List (String × β) → List (String × β) → Bool
  | [], [] => true
  | (a, x) :: l, (b, y) :: l' => strEqK a b && eqv x y && bucketBeq eqv l l'
  | _, _ => false

theorem bucketBeq_sound {β : Type} {eqv : β → β → Bool} (he : ∀ x y, eqv x y = true → x = y) :
    ∀ {l l' : List (String × β)}, bucketBeq eqv l l' = true → l = l'
  | [], [], _ => rfl
  | (a, x) :: l, (b, y) :: l', h => by
    simp only [bucketBeq, Bool.and_eq_true] at h
    rw [(strEqK_iff a b).1 h.1.1, he x y h.1.2, bucketBeq_sound he h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [bucketBeq] at h

/-- The equality of two trees, which the kernel decides quickly: the
hashes by `Nat.beq`, the names by `strEqK`, the values by `eqv`. -/
def beqWith {β : Type} (eqv : β → β → Bool) : HTree β → HTree β → Bool
  | .nil, .nil => true
  | .node h b lo hi, .node h' b' lo' hi' =>
    Nat.beq h h' && bucketBeq eqv b b' && beqWith eqv lo lo' && beqWith eqv hi hi'
  | _, _ => false

theorem beqWith_sound {β : Type} {eqv : β → β → Bool} (he : ∀ x y, eqv x y = true → x = y) :
    ∀ {a b : HTree β}, beqWith eqv a b = true → a = b
  | .nil, .nil, _ => rfl
  | .node h b lo hi, .node h' b' lo' hi', e => by
    simp only [beqWith, Bool.and_eq_true] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    rw [Nat.eq_of_beq_eq_true e1, bucketBeq_sound he e2, beqWith_sound he e3, beqWith_sound he e4]
  | .nil, .node .., e | .node .., .nil, e => by simp [beqWith] at e

/-- The equality of two sets of names. -/
def beq (a b : HTree Unit) : Bool := beqWith (fun _ _ => true) a b

theorem beq_sound {a b : HTree Unit} (h : beq a b = true) : a = b :=
  beqWith_sound (fun _ _ _ => rfl) h

/-- The map of a search tree. -/
theorem ofTree_foldl {β α : Type} (key : α → String) (val : α → β) :
    ∀ (l : List α) (t : HTree β),
      KMap.ofTree (l.foldl (fun t a => t.ins (key a) (val a)) t) =
        l.foldl (fun m a => m.insert (key a) (val a)) (KMap.ofTree t)
  | [], _ => rfl
  | a :: l, t => ofTree_foldl key val l (t.ins (key a) (val a))

end HTree

namespace Check

open LeanCFrontend.Ast

/-! ## The summary of a header program -/

/-- The step of `programVMStatics`. -/
def vmStaticsF (acc : List String) (f : FunctionDecl) : List String :=
  match f.body with
  | some b => vmStaticsS acc b.body
  | none => acc

/-- `programVMStatics`, over the lists (which the kernel walks in linear
time; `Array.foldl` indexes the array). -/
theorem programVMStatics_eq (p : Program) :
    programVMStatics p = (p.functions.toList ++ p.sharedFunctions.toList).foldl vmStaticsF [] := by
  rw [programVMStatics, ← Array.foldl_toList, Array.toList_append]
  rfl


/-- The names of the entries of `p` with linkage: its objects with linkage
and its functions (those `nameUnused` looks for). -/
def entryNames (p : Program) : List String :=
  (p.globals.toList.filter (·.linkage != .none)).map (·.name) ++ p.functions.toList.map (·.name)

/-- The other names of the symbols of `p`. -/
def sharedNames (p : Program) : List String :=
  p.sharedGlobals.toList.map (·.name) ++ p.sharedFunctions.toList.map (·.name)

/-- The names and symbols of a header program that its units' tails are
checked against (`checkTail`), as search trees, frozen with the header
program (the embedder computes it and the header's proof checks it,
`checkHeader`). -/
structure HeaderSummary where
  /-- The symbols of the objects. -/
  globals : HTree Unit
  /-- The symbols of the functions. -/
  functions : HTree Unit
  /-- The symbols of the string literals. -/
  strings : HTree Unit
  /-- `entryNames`. -/
  entryNames : HTree Unit
  /-- `sharedNames`. -/
  sharedNames : HTree Unit
  /-- The symbol table (`buildSyms`), as a search tree (`symTree`): the
  units' functions are checked with it and the tail's symbols, so that a
  unit does not build the header's table again (issue #421). -/
  syms : HTree Sym
  /-- The table of the other names (`buildShared`, `sharedTree`). -/
  shared : HTree Sym

/-- The equality of linkages. -/
def linkageBeq : Linkage → Linkage → Bool
  | .external, .external | .internal, .internal | .none, .none => true
  | _, _ => false

theorem linkageBeq_sound : ∀ {a b : Linkage}, linkageBeq a b = true → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | simp [linkageBeq] at h

/-- The equality of two entries of a symbol table, which the kernel decides
quickly (the names by `strEqK`, the types by `QualType.beqK` and
`FunType.beqK`), for `checkHeader`; the compiled code compares the types
as graphs (`Sym.beqKFast`). -/
def Sym.beqK : Sym → Sym → Bool
  | .global g, .global g' => strEqK g.name g'.name && strEqK g.symbol g'.symbol &&
      QualType.beqK g.type g'.type && linkageBeq g.linkage g'.linkage
  | .function f, .function f' => strEqK f.name f'.name && strEqK f.symbol f'.symbol &&
      FunType.beqK f.type f'.type
  | .string s, .string s' => strEqK s.symbol s'.symbol && decide (s.elem = s'.elem) && Nat.beq s.size s'.size
  | _, _ => false

/-- `Sym.beqK` for the compiled code: the types by `qtSame` and `ftSame`,
which visit a type shared within a declaration's type once. -/
def Sym.beqKFast : Sym → Sym → Bool
  | .global g, .global g' => strEqK g.name g'.name && strEqK g.symbol g'.symbol &&
      qtSame g.type g'.type && linkageBeq g.linkage g'.linkage
  | .function f, .function f' => strEqK f.name f'.name && strEqK f.symbol f'.symbol &&
      ftSame f.type f'.type
  | .string s, .string s' => strEqK s.symbol s'.symbol && decide (s.elem = s'.elem) && Nat.beq s.size s'.size
  | _, _ => false

@[csimp] theorem Sym.beqK_eq_fast : @Sym.beqK = @Sym.beqKFast := by
  funext a b
  cases a <;> cases b <;> simp only [Sym.beqK, Sym.beqKFast, QualType.beqK_eq, FunType.beqK_eq, qtSame, ftSame]

theorem Sym.beqK_sound : ∀ (a b : Sym), a.beqK b = true → a = b
  | .global ⟨n, s, t, l⟩, .global ⟨n', s', t', l'⟩, h => by
    simp only [Sym.beqK, Bool.and_eq_true, QualType.beqK_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [(strEqK_iff _ _).1 h1, (strEqK_iff _ _).1 h2, (QualType.beqS_iff _ _).1 h3, linkageBeq_sound h4]
  | .function ⟨n, s, t⟩, .function ⟨n', s', t'⟩, h => by
    simp only [Sym.beqK, Bool.and_eq_true, FunType.beqK_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [(strEqK_iff _ _).1 h1, (strEqK_iff _ _).1 h2, (FunType.beqS_iff _ _).1 h3]
  | .string ⟨n, e, z⟩, .string ⟨n', e', z'⟩, h => by
    simp only [Sym.beqK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, rfl⟩, h3⟩ := h
    rw [(strEqK_iff _ _).1 h1, Nat.eq_of_beq_eq_true h3]
  | .global _, .function _, h | .global _, .string _, h | .function _, .global _, h
  | .function _, .string _, h | .string _, .global _, h | .string _, .function _, h => by
    simp [Sym.beqK] at h

/-- `buildSyms p`, as a search tree (`ofTree_symTree`). -/
def symTree (p : Program) : HTree Sym :=
  let t := p.globals.toList.foldl (fun t g => t.ins g.symbol (.global g.toSym)) .nil
  let t := p.functions.toList.foldl (fun t f => t.ins f.symbol (.function f.toSym)) t
  p.strings.toList.foldl (fun t s => t.ins s.symbol (.string s.toSym)) t

/-- `buildShared p`, as a search tree (`ofTree_sharedTree`). -/
def sharedTree (p : Program) : HTree Sym :=
  let t := p.sharedGlobals.toList.foldl (fun t g => t.ins g.name (.global g.toSym)) .nil
  p.sharedFunctions.toList.foldl (fun t f => t.ins f.name (.function f.toSym)) t

theorem ofTree_symTree (p : Program) : KMap.ofTree (symTree p) = buildSyms p := by
  simp only [symTree, buildSyms, insertSyms, HTree.ofTree_foldl]; rfl

theorem ofTree_sharedTree (p : Program) : KMap.ofTree (sharedTree p) = buildShared p := by
  simp only [sharedTree, buildShared, insertShared, HTree.ofTree_foldl]; rfl

/-- The summary of `p`. -/
def HeaderSummary.of (p : Program) : HeaderSummary where
  globals := .ofList (p.globals.toList.map (·.symbol))
  functions := .ofList (p.functions.toList.map (·.symbol))
  strings := .ofList (p.strings.toList.map (·.symbol))
  entryNames := .ofList (Check.entryNames p)
  sharedNames := .ofList (Check.sharedNames p)
  syms := symTree p
  shared := sharedTree p

/-- `S` is the summary of `p`, and the symbols `p`'s `vmStatic`
statements declare are of `p`'s objects. -/
def checkHeader (p : Program) (S : HeaderSummary) : Bool :=
  let S' := HeaderSummary.of p
  S.globals.beq S'.globals && S.functions.beq S'.functions && S.strings.beq S'.strings &&
    S.entryNames.beq S'.entryNames && S.sharedNames.beq S'.sharedNames &&
    S.syms.beqWith Sym.beqK S'.syms && S.shared.beqWith Sym.beqK S'.shared &&
    ((p.functions.toList ++ p.sharedFunctions.toList).foldl vmStaticsF []).all S.globals.mem

/-- What a unit on the header program `H` needs of it: `WellTyped t H`,
`S` its summary, and the `vmStatic` statements of `H` declaring objects
of `H` only. Proved once for the header (`headerOK_of_parts`). -/
structure HeaderOK (t : Target) (H : Program) (S : HeaderSummary) : Prop where
  wellTyped : WellTyped t H
  summary : S = HeaderSummary.of H
  vmStatics : ∀ s ∈ programVMStatics H, s ∈ H.globals.toList.map (·.symbol)

theorem headerOK_of_wellTyped {t : Target} {H : Program} {S : HeaderSummary} (hW : WellTyped t H)
    (h : checkHeader H S = true) : HeaderOK t H S := by
  simp only [checkHeader, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h8⟩, h6⟩ := h
  have hS : S = HeaderSummary.of H := by
    obtain ⟨a, b, c, d, e, f, g⟩ := S
    simp only [HeaderSummary.of] at h1 h2 h3 h4 h5 h7 h8 ⊢
    rw [HTree.beq_sound h1, HTree.beq_sound h2, HTree.beq_sound h3, HTree.beq_sound h4, HTree.beq_sound h5,
      HTree.beqWith_sound Sym.beqK_sound h7, HTree.beqWith_sound Sym.beqK_sound h8]
  refine ⟨hW, hS, fun s hs => ?_⟩
  have := h6 s (programVMStatics_eq H ▸ hs)
  rw [hS] at this
  simpa [HeaderSummary.of] using this

/-- **The header's part**, once: `HeaderOK` from the parts of `WellTyped t H`
(`wellTyped_of_parts`) and `checkHeader`. -/
theorem headerOK_of_parts {t : Target} {H : Program} {S : HeaderSummary}
    (hF : checkProgramFacts t H = true) (hS : checkHeader H S = true) (hg : GlobalsFrom t H 0)
    (hf : FunctionsFrom t H 0) (hsg : SharedGlobalsFrom t H 0) (hsf : SharedFunctionsFrom t H 0) :
    HeaderOK t H S :=
  headerOK_of_wellTyped (wellTyped_of_parts hF hg hf hsg hsf) hS

/-! ## The tail -/

/-- The symbols the tail adds (as `allSymbols`). -/
def _root_.LeanCFrontend.Ast.Tail.symbols (T : Tail) : List String :=
  T.globals.toList.map (·.symbol) ++ T.functions.toList.map (·.symbol) ++ T.strings.toList.map (·.symbol)

/-- The other names of symbols the tail adds. -/
def _root_.LeanCFrontend.Ast.Tail.sharedNames (T : Tail) : List String :=
  T.sharedGlobals.toList.map (·.name) ++ T.sharedFunctions.toList.map (·.name)

/-- The names of the entries with linkage the tail adds (as `entryNames`). -/
def _root_.LeanCFrontend.Ast.Tail.entryNames (T : Tail) : List String :=
  (T.globals.toList.filter (·.linkage != .none)).map (·.name) ++ T.functions.toList.map (·.name)

/-- No entry of the tail with linkage has the name `n` (as `nameUnused`). -/
def _root_.LeanCFrontend.Ast.Tail.nameUnused (T : Tail) (n : String) : Bool :=
  !T.entryNames.contains n

/-- The symbols the `vmStatic` statements of the tail's bodies declare (as
`programVMStatics`). -/
def _root_.LeanCFrontend.Ast.Tail.vmStatics (T : Tail) : List String :=
  (T.functions.toList ++ T.sharedFunctions.toList).foldl vmStaticsF []

/-- One of the symbols of the summary's program (`allSymbols`). -/
def HeaderSummary.hasSymbol (S : HeaderSummary) (x : String) : Bool :=
  S.globals.mem x || S.functions.mem x || S.strings.mem x

/-- `l` has no repeated name and none that `inH` holds of. -/
def freshFrom (inH : String → Bool) (l : List String) : Bool :=
  (insertFresh {} l).isSome && l.all fun x => !inH x

theorem freshFrom_spec {inH : String → Bool} {l : List String} (h : freshFrom inH l = true) :
    l.Nodup ∧ ∀ x ∈ l, inH x = false := by
  simp only [freshFrom, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 h.1
  exact ⟨(insertFresh_spec _ _ _ hs').1, h.2⟩

/-- The nodes of the types of the tail's typedefs, decided well formed or
not (as `globalTypes` for a program: a chain of typedefs that share their
components is decided once per node in the compiled code). The kernel
never reduces it: `tyOKQ` is `tyOK` whatever the memo. -/
def tailTypes (t : Target) (H : Program) (T : Tail) : TypeMemo.Cache (tyDag t H) :=
  T.typedefs.foldl (fun S td => (TypeMemo.askWith (tyDag t H) (tyDagSlow t H) (tyDagSlow_eq t H) S td.2.ty).1.2)
    (TypeMemo.Cache.empty _)

/-- **The tail's facts**: the facts of `WellTyped t (H.extend T)` about the
program as a whole that concern the tail, and its cross-facts against the
header program, decided over the tail and the header's summary `S` only
(`H` itself is read only for the type tables, by the types of the tail's
typedefs); and the conditions of `H ≤ H.extend T` (`extends_extend`): the
tail adds no thread-local object and no undefined weak symbol. -/
def checkTail (t : Target) (S : HeaderSummary) (H : Program) (T : Tail) : Bool :=
  T.globals.toList.all (fun g => !g.threadLocal && !weakGlobal g) &&
  T.functions.toList.all (fun f => !weakFunction f) &&
  freshFrom S.hasSymbol T.symbols &&
  T.strings.toList.all (stringWFB t) &&
  freshFrom S.sharedNames.mem T.sharedNames &&
  T.entryNames.all (fun n => !S.sharedNames.mem n) &&
  T.sharedGlobals.toList.all (fun g =>
    (T.globals.toList.any (·.symbol == g.symbol) || S.globals.mem g.symbol) &&
      g.status == .declaration && g.init.isNone && !S.entryNames.mem g.name && T.nameUnused g.name) &&
  T.sharedFunctions.toList.all (fun f =>
    (T.functions.toList.any (·.symbol == f.symbol) || S.functions.mem f.symbol) &&
      (f.definition == .none || f.definition == .inlineOnly) && !S.entryNames.mem f.name &&
      T.nameUnused f.name) &&
  (let S := tailTypes t H T; T.typedefs.toList.all (fun td => tyOKQ S td.2)) &&
  T.vmStatics.all (fun s => !S.globals.mem s) &&
  T.globals.toList.all (fun g => !isVMTy g.type.ty || T.vmStatics.count g.symbol == 1) &&
  T.fileAsms.toList.all (fun a => asmBytesOK a.template a.bytes)

/-- The tail adds no named constant (`ConstsExtend`, for `GlobalWT.extend`). -/
def checkTailConsts (T : Tail) : Bool :=
  T.globals.toList.all fun g => !(g.type.quals.const && g.init.isSome)

/-! ## Extension by construction -/

theorem drop_append_length {α : Type} (l l' : List α) {n : Nat} (h : l.length = n) :
    (l ++ l').drop n = l' := by
  subst h; simp

/-- **`H ≤ H.extend T`**, given that the tail adds no thread-local object
and no undefined weak symbol. -/
theorem extends_extend {H : Program} {T : Tail}
    (hg : ∀ g ∈ T.globals.toList, g.threadLocal = false ∧ weakGlobal g = false)
    (hf : ∀ f ∈ T.functions.toList, weakFunction f = false) : H ≤ H.extend T where
  globals := List.prefix_append _ _
  functions := List.prefix_append _ _
  strings := List.prefix_append _ _
  sharedGlobals := List.prefix_append _ _
  sharedFunctions := List.prefix_append _ _
  newGlobals g hm := by
    rw [Program.extend_globals, drop_append_length _ _ (Array.length_toList)] at hm
    exact hg g hm
  newFunctions f hm := by
    rw [Program.extend_functions, drop_append_length _ _ (Array.length_toList)] at hm
    exact hf f hm
  composites := rfl
  enums := rfl
  builtins := rfl

theorem constsExtend_extend {H : Program} {T : Tail} (h : checkTailConsts T = true) :
    ConstsExtend H (H.extend T) := by
  intro g hm
  rw [Program.extend_globals, drop_append_length _ _ (Array.length_toList)] at hm
  have := List.all_eq_true.1 h g hm
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at this
  simp only [Bool.and_eq_false_iff]
  exact this

/-! ## The tail's parts -/

/-- The tail's objects from `i` on are well typed in the unit. -/
abbrev TailGlobalsFrom (t : Target) (H : Program) (T : Tail) (i : Nat) : Prop :=
  AllFrom (GlobalWT t (H.extend T)) T.globals.toList i

/-- The tail's functions from `i` on are well typed in the unit, given
that `S` is the summary of `H` (which `HeaderOK` gives): they are checked
with `S`'s symbol tables (`checkTailFunctionsFrom`). -/
abbrev TailFunctionsFrom (t : Target) (S : HeaderSummary) (H : Program) (T : Tail) (i : Nat) : Prop :=
  S = HeaderSummary.of H → AllFrom (FunctionWT t (H.extend T)) T.functions.toList i

abbrev TailSharedGlobalsFrom (t : Target) (H : Program) (T : Tail) (i : Nat) : Prop :=
  AllFrom (GlobalWT t (H.extend T)) T.sharedGlobals.toList i

abbrev TailSharedFunctionsFrom (t : Target) (S : HeaderSummary) (H : Program) (T : Tail) (i : Nat) :
    Prop :=
  S = HeaderSummary.of H → AllFrom (FunctionWT t (H.extend T)) T.sharedFunctions.toList i

/-- The context of the tail's functions in the unit `H.extend T`: the
unit's (`programCtx`), but for the symbol tables, which are `S`'s, frozen
with `H` (`HeaderSummary.syms`, `HeaderSummary.shared`), with the tail's
symbols and other names inserted, rather than built again from `H`'s
declarations (issue #421). -/
def tailCtx (t : Target) (S : HeaderSummary) (H : Program) (T : Tail) : Ctx :=
  let p := H.extend T
  -- (Field by field, not `{ programCtx .. with }`, so that the compiled
  -- code does not build `programCtx`'s tables only to drop them.)
  { env := Env.global t p,
    syms := insertSyms (KMap.ofTree S.syms) T.globals.toList T.functions.toList T.strings.toList,
    shared := insertShared (KMap.ofTree S.shared) T.sharedGlobals.toList T.sharedFunctions.toList,
    consts := constTable p, gtys := globalTypes t p, gvms := nonVMTypes p }

theorem tailCtx_valid {t : Target} {S : HeaderSummary} {H : Program} {T : Tail}
    (hS : S = HeaderSummary.of H) : (tailCtx t S H T).Valid := by
  subst hS
  have hV := programCtx_valid t (H.extend T) (globalTypes t (H.extend T)) (nonVMTypes (H.extend T))
  refine ⟨fun s x h => ?_, fun n x h => ?_, hV.vars, hV.scope, hV.blockSet, hV.labels, hV.labelsNodup,
    hV.consts, hV.labelLive⟩
  · rcases insertSyms_ok _ _ _ _ s x h with h | h
    · exact h.append_left
    · rw [HeaderSummary.of, ofTree_symTree] at h
      exact (buildSyms_ok H s x h).append
  · rcases insertShared_ok _ _ _ n x h with h | h
    · exact h.append_left
    · rw [HeaderSummary.of, ofTree_sharedTree] at h
      exact (buildShared_ok H n x h).append

/-- `checkFunctionPart` of the unit on `xs`, in `tailCtx`, built once. -/
def checkTailFunctionsIn (t : Target) (S : HeaderSummary) (H : Program) (T : Tail)
    (xs : List FunctionDecl) : Bool :=
  let C := tailCtx t S H T
  xs.all fun f => (checkFunction C f).isOk

theorem tailFunction_sound {t : Target} {S : HeaderSummary} {H : Program} {T : Tail} {f : FunctionDecl}
    (hS : S = HeaderSummary.of H) (h : (checkFunction (tailCtx t S H T) f).isOk = true) :
    FunctionWT t (H.extend T) f :=
  checkFunction_sound (tailCtx_valid hS) f (isOk_eq_ok h)

/-- The check of the tail's objects `i` to `i + n - 1`, in the unit. -/
def checkTailGlobalsFrom (t : Target) (H : Program) (T : Tail) (i n : Nat) : Bool :=
  checkGlobalsIn t (H.extend T) (chunk T.globals.toList i n)

def checkTailFunctionsFrom (t : Target) (S : HeaderSummary) (H : Program) (T : Tail) (i n : Nat) : Bool :=
  checkTailFunctionsIn t S H T (chunk T.functions.toList i n)

def checkTailSharedGlobalsFrom (t : Target) (H : Program) (T : Tail) (i n : Nat) : Bool :=
  checkGlobalsIn t (H.extend T) (chunk T.sharedGlobals.toList i n)

def checkTailSharedFunctionsFrom (t : Target) (S : HeaderSummary) (H : Program) (T : Tail) (i n : Nat) :
    Bool :=
  checkTailFunctionsIn t S H T (chunk T.sharedFunctions.toList i n)

section
variable {t : Target} {S : HeaderSummary} {H : Program} {T : Tail} {i n : Nat}

theorem tailGlobalsFrom_done (h : T.globals.size ≤ i) : TailGlobalsFrom t H T i :=
  AllFrom.done (by simpa using h)

theorem tailFunctionsFrom_done (h : T.functions.size ≤ i) : TailFunctionsFrom t S H T i :=
  fun _ => AllFrom.done (by simpa using h)

theorem tailSharedGlobalsFrom_done (h : T.sharedGlobals.size ≤ i) : TailSharedGlobalsFrom t H T i :=
  AllFrom.done (by simpa using h)

theorem tailSharedFunctionsFrom_done (h : T.sharedFunctions.size ≤ i) :
    TailSharedFunctionsFrom t S H T i :=
  fun _ => AllFrom.done (by simpa using h)

theorem tailGlobalsFrom_step (h : checkTailGlobalsFrom t H T i n = true)
    (h' : TailGlobalsFrom t H T (i + n)) : TailGlobalsFrom t H T i :=
  AllFrom.step (fun _ => globalPart_sound) h h'

theorem tailFunctionsFrom_step (h : checkTailFunctionsFrom t S H T i n = true)
    (h' : TailFunctionsFrom t S H T (i + n)) : TailFunctionsFrom t S H T i :=
  fun hS => AllFrom.step (fun _ => tailFunction_sound hS) h (h' hS)

theorem tailSharedGlobalsFrom_step (h : checkTailSharedGlobalsFrom t H T i n = true)
    (h' : TailSharedGlobalsFrom t H T (i + n)) : TailSharedGlobalsFrom t H T i :=
  AllFrom.step (fun _ => globalPart_sound) h h'

theorem tailSharedFunctionsFrom_step (h : checkTailSharedFunctionsFrom t S H T i n = true)
    (h' : TailSharedFunctionsFrom t S H T (i + n)) : TailSharedFunctionsFrom t S H T i :=
  fun hS => AllFrom.step (fun _ => tailFunction_sound hS) h (h' hS)

/-- `H`'s objects from `i` on are well typed in the unit: for a tail that
adds a named constant, where they do not carry over (`ConstsExtend`). -/
abbrev HeaderGlobalsFrom (t : Target) (H : Program) (T : Tail) (i : Nat) : Prop :=
  AllFrom (GlobalWT t (H.extend T)) H.globals.toList i

abbrev HeaderSharedGlobalsFrom (t : Target) (H : Program) (T : Tail) (i : Nat) : Prop :=
  AllFrom (GlobalWT t (H.extend T)) H.sharedGlobals.toList i

theorem headerGlobalsFrom_done (h : H.globals.size ≤ i) : HeaderGlobalsFrom t H T i :=
  AllFrom.done (by simpa using h)

theorem headerSharedGlobalsFrom_done (h : H.sharedGlobals.size ≤ i) : HeaderSharedGlobalsFrom t H T i :=
  AllFrom.done (by simpa using h)

theorem headerGlobalsFrom_step (h : checkGlobalsIn t (H.extend T) (chunk H.globals.toList i n) = true)
    (h' : HeaderGlobalsFrom t H T (i + n)) : HeaderGlobalsFrom t H T i :=
  AllFrom.step (fun _ => globalPart_sound) h h'

theorem headerSharedGlobalsFrom_step
    (h : checkGlobalsIn t (H.extend T) (chunk H.sharedGlobals.toList i n) = true)
    (h' : HeaderSharedGlobalsFrom t H T (i + n)) : HeaderSharedGlobalsFrom t H T i :=
  AllFrom.step (fun _ => globalPart_sound) h h'

end

/-! ## The facts of the unit -/

section facts
set_option smartUnfolding false

theorem tyOK_extend (t : Target) (H : Program) (T : Tail) : tyOK t (H.extend T) = tyOK t H := by
  funext x; with_unfolding_all rfl

theorem sizeOfTy_extend (t : Target) (H : Program) (T : Tail) :
    sizeOfTy t (H.extend T) = sizeOfTy t H := by
  funext x; with_unfolding_all rfl

theorem isIntegerTy_extend (H : Program) (T : Tail) : isIntegerTy (H.extend T) = isIntegerTy H := by
  funext x; with_unfolding_all rfl

theorem compositeWF_extend {t : Target} {H : Program} {T : Tail} {C : Composite}
    (h : CompositeWF t H C) : CompositeWF t (H.extend T) C := by
  unfold CompositeWF MemberWF TransparentWF at h ⊢
  rw [tyOK_extend, sizeOfTy_extend, isIntegerTy_extend]
  with_unfolding_all exact h

end facts

/-! ## The `vmStatic` statements of a unit -/

theorem vmStaticsS_append (s : Stmt) :
    ∀ acc acc' : List String, vmStaticsS (acc ++ acc') s = vmStaticsS acc s ++ acc' := by
  apply Stmt.rec
    (motive_1 := fun e => ∀ acc acc' : List String, vmStaticsE (acc ++ acc') e = vmStaticsE acc e ++ acc')
    (motive_2 := fun n => ∀ acc acc' : List String, vmStaticsN (acc ++ acc') n = vmStaticsN acc n ++ acc')
    (motive_3 := fun s => ∀ l : List InitStep,
      (∀ acc acc' : List String, vmStaticsIs (acc ++ acc') l = vmStaticsIs acc l ++ acc') →
      ∀ acc acc' : List String, vmStaticsIs (acc ++ acc') (s :: l) = vmStaticsIs acc (s :: l) ++ acc')
    (motive_4 := fun s => ∀ acc acc' : List String, vmStaticsS (acc ++ acc') s = vmStaticsS acc s ++ acc')
    (motive_5 := fun a => ∀ acc acc' : List String,
      vmStaticsEs (acc ++ acc') a.toList = vmStaticsEs acc a.toList ++ acc')
    (motive_6 := fun a => ∀ acc acc' : List String,
      vmStaticsIs (acc ++ acc') a.toList = vmStaticsIs acc a.toList ++ acc')
    (motive_7 := fun a => ∀ acc acc' : List String,
      vmStaticsSs (acc ++ acc') a.toList = vmStaticsSs acc a.toList ++ acc')
    (motive_8 := fun o => ∀ acc acc' : List String, vmStaticsO (acc ++ acc') o = vmStaticsO acc o ++ acc')
    (motive_9 := fun l => ∀ acc acc' : List String, vmStaticsEs (acc ++ acc') l = vmStaticsEs acc l ++ acc')
    (motive_10 := fun l => ∀ acc acc' : List String, vmStaticsIs (acc ++ acc') l = vmStaticsIs acc l ++ acc')
    (motive_11 := fun l => ∀ acc acc' : List String, vmStaticsSs (acc ++ acc') l = vmStaticsSs acc l ++ acc')
  all_goals first
    | (intros; simp_all [vmStaticsE, vmStaticsN, vmStaticsO, vmStaticsEs, vmStaticsIs, vmStaticsS,
        vmStaticsSs]; done)
    | (rename_i h1 h2; intros; exact h1 _ h2 _ _)
    | (rename_i h1 h2; exact h1 _ h2)

theorem vmStaticsF_append (f : FunctionDecl) (acc acc' : List String) :
    vmStaticsF (acc ++ acc') f = vmStaticsF acc f ++ acc' := by
  unfold vmStaticsF
  cases f.body with
  | none => rfl
  | some b => exact vmStaticsS_append b.body acc acc'

theorem foldl_vmStaticsF (l : List FunctionDecl) (acc : List String) :
    l.foldl vmStaticsF acc = l.foldl vmStaticsF [] ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons f l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (vmStaticsF [] f), List.append_assoc, ← vmStaticsF_append, List.nil_append]

theorem count_foldl_vmStaticsF_append (s : String) (l l' : List FunctionDecl) :
    ((l ++ l').foldl vmStaticsF []).count s = (l.foldl vmStaticsF []).count s + (l'.foldl vmStaticsF []).count s := by
  rw [List.foldl_append, foldl_vmStaticsF l', List.count_append, Nat.add_comm]

/-- The `vmStatic` statements of the unit: those of the header program's
bodies and those of the tail's. -/
theorem count_programVMStatics_extend (s : String) (H : Program) (T : Tail) :
    (programVMStatics (H.extend T)).count s = (programVMStatics H).count s + T.vmStatics.count s := by
  rw [programVMStatics_eq, programVMStatics_eq, Tail.vmStatics, Program.extend_functions,
    Program.extend_sharedFunctions]
  simp only [count_foldl_vmStaticsF_append, List.append_assoc]
  omega

/-! ## `WellTyped` of a unit -/

theorem nameUnused_iff (p : Program) (n : String) : nameUnused p n = true ↔ n ∉ entryNames p := by
  simp [nameUnused, entryNames, ← Array.any_toList]

theorem Tail.nameUnused_iff (T : Tail) (n : String) : T.nameUnused n = true ↔ n ∉ T.entryNames := by
  simp [Tail.nameUnused]

theorem entryNames_extend (H : Program) (T : Tail) (n : String) :
    n ∈ entryNames (H.extend T) ↔ n ∈ entryNames H ∨ n ∈ T.entryNames := by
  simp only [entryNames, Tail.entryNames, Program.extend_globals, Program.extend_functions,
    List.filter_append, List.map_append, List.mem_append]
  constructor
  · rintro ((h | h) | (h | h)) <;> simp [h]
  · rintro ((h | h) | (h | h)) <;> simp [h]

theorem any_extend_globals (H : Program) (T : Tail) (f : GlobalVar → Bool) :
    (H.extend T).globals.any f = (H.globals.toList.any f || T.globals.toList.any f) := by
  rw [← Array.any_toList, Program.extend_globals, List.any_append]

theorem any_extend_functions (H : Program) (T : Tail) (f : FunctionDecl → Bool) :
    (H.extend T).functions.any f = (H.functions.toList.any f || T.functions.toList.any f) := by
  rw [← Array.any_toList, Program.extend_functions, List.any_append]

theorem symbols_perm (H : Program) (T : Tail) :
    (allSymbols (H.extend T)).Perm (allSymbols H ++ T.symbols) := by
  simp only [allSymbols, Tail.symbols, Program.extend_globals, Program.extend_functions,
    Program.extend_strings, List.map_append]
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega

theorem sharedNames_perm (H : Program) (T : Tail) :
    ((H.extend T).sharedGlobals.toList.map (·.name) ++ (H.extend T).sharedFunctions.toList.map (·.name)).Perm
      (sharedNames H ++ T.sharedNames) := by
  simp only [sharedNames, Tail.sharedNames, Program.extend_sharedGlobals, Program.extend_sharedFunctions,
    List.map_append]
  exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega

theorem nodup_of_fresh {l l' : List String} {inH : String → Bool} (hl : l.Nodup)
    (hS : ∀ x, inH x = true ↔ x ∈ l) (h : freshFrom inH l' = true) : (l ++ l').Nodup := by
  obtain ⟨h1, h2⟩ := freshFrom_spec h
  refine List.nodup_append.2 ⟨hl, h1, fun a ha b hb e => ?_⟩
  subst e
  have h3 := h2 a hb
  rw [(hS a).2 ha] at h3
  exact Bool.false_ne_true h3.symm

/-- **`WellTyped` of a unit `H.extend T`**, from `HeaderOK t H S` (proved
once for the header program), the tail's facts (`checkTail`), the
judgements of `H`'s objects in the unit (`hgH`, `hsgH`: for a tail without
named constants, `wellTyped_extend` gives them), and the judgements of
the tail's objects and functions. -/
theorem wellTyped_extend_of_globals {t : Target} {H : Program} {S : HeaderSummary} {T : Tail}
    (hH : HeaderOK t H S) (hT : checkTail t S H T = true)
    (hgH : ∀ g ∈ H.globals.toList, GlobalWT t (H.extend T) g)
    (hsgH : ∀ g ∈ H.sharedGlobals.toList, GlobalWT t (H.extend T) g)
    (hg : TailGlobalsFrom t H T 0) (hf : TailFunctionsFrom t S H T 0)
    (hsg : TailSharedGlobalsFrom t H T 0) (hsf : TailSharedFunctionsFrom t S H T 0) :
    WellTyped t (H.extend T) := by
  obtain ⟨hW, rfl, hV⟩ := hH
  simp only [checkTail, tyOKQ, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTg, hTf⟩, hsym⟩, hstr⟩, hsn⟩, hen⟩, hsgo⟩, hsfo⟩, htd⟩, hvs⟩, hvg⟩, hfa⟩ := hT
  have hx : H ≤ H.extend T := extends_extend (fun g hm => hTg g hm) (fun f hm => hTf f hm)
  have hsymH : ∀ x, (HeaderSummary.of H).hasSymbol x = true ↔ x ∈ allSymbols H := fun x => by
    simp [HeaderSummary.of, HeaderSummary.hasSymbol, allSymbols, or_assoc]
  have hsnH : ∀ x, (HeaderSummary.of H).sharedNames.mem x = true ↔ x ∈ sharedNames H := fun x => by
    simp [HeaderSummary.of]
  have henH : ∀ x, (HeaderSummary.of H).entryNames.mem x = true ↔ x ∈ entryNames H := fun x => by
    simp [HeaderSummary.of]
  have hglH : ∀ x, (HeaderSummary.of H).globals.mem x = true ↔ x ∈ H.globals.toList.map (·.symbol) :=
    fun x => by simp [HeaderSummary.of]
  have hfnH : ∀ x, (HeaderSummary.of H).functions.mem x = true ↔ x ∈ H.functions.toList.map (·.symbol) :=
    fun x => by simp [HeaderSummary.of]
  obtain ⟨_, hTfresh⟩ := freshFrom_spec hsym
  -- A tail entry's name with linkage is not one of `H`'s other names.
  have hTen : ∀ n ∈ T.entryNames, n ∉ sharedNames H := fun n hn hm => by
    have := hen n hn; rw [(hsnH n).2 hm] at this; exact Bool.false_ne_true this.symm
  refine
    { target := hW.target
      symbolsUnique := (symbols_perm H T).nodup_iff.2 (nodup_of_fresh hW.symbolsUnique hsymH hsym)
      composites := fun C hm => compositeWF_extend (hW.composites C hm)
      acyclic := hW.acyclic
      enums := hW.enums
      strings := fun s hm => ?_
      globals := fun g hm => ?_
      functions := fun f hm => ?_
      sharedNames := (sharedNames_perm H T).nodup_iff.2 (nodup_of_fresh hW.sharedNames hsnH hsn)
      sharedGlobals := fun g hm => ?_
      sharedFunctions := fun f hm => ?_
      sharedGlobalsOK := fun g hm => ?_
      sharedFunctionsOK := fun f hm => ?_
      typedefs := fun td hm => ?_
      vmStatics := fun g hm hvm => ?_
      fileAsms := fun a hm => ?_ }
  · rw [Program.extend_strings, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hW.strings s hm
    · exact stringWFB_sound (hstr s hm)
  · rw [Program.extend_globals, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hgH g hm
    · exact hg g (by simpa using hm)
  · rw [Program.extend_functions, List.mem_append] at hm
    rcases hm with hm | hm
    · exact (hW.functions f hm).extend hx
    · exact hf rfl f (by simpa using hm)
  · rw [Program.extend_sharedGlobals, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hsgH g hm
    · exact hsg g (by simpa using hm)
  · rw [Program.extend_sharedFunctions, List.mem_append] at hm
    rcases hm with hm | hm
    · exact (hW.sharedFunctions f hm).extend hx
    · exact hsf rfl f (by simpa using hm)
  · rw [Program.extend_sharedGlobals, List.mem_append] at hm
    simp only [sharedGlobalOK, any_extend_globals, Bool.and_eq_true, Bool.or_eq_true, nameUnused_iff,
      entryNames_extend, not_or]
    rcases hm with hm | hm
    · have h := hW.sharedGlobalsOK g hm
      simp only [sharedGlobalOK, Bool.and_eq_true, nameUnused_iff] at h
      refine ⟨⟨⟨.inl (by simpa [← Array.any_toList] using h.1.1.1), h.1.1.2⟩, h.1.2⟩, h.2, fun hn => ?_⟩
      exact hTen _ hn (by simpa [sharedNames] using .inl ⟨g, by simpa using hm, rfl⟩)
    · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hsgo g hm
      refine ⟨⟨⟨?_, by simpa using h2⟩, h3⟩, fun hn => ?_, (Tail.nameUnused_iff T _).1 h5⟩
      · rcases h1 with h1 | h1
        · exact .inr h1
        · exact .inl (by simpa [← Array.any_toList] using (hglH _).1 h1)
      · rw [(henH _).2 hn] at h4; exact Bool.false_ne_true h4.symm
  · rw [Program.extend_sharedFunctions, List.mem_append] at hm
    simp only [sharedFunctionOK, any_extend_functions, Bool.and_eq_true, Bool.or_eq_true, nameUnused_iff,
      entryNames_extend, not_or]
    rcases hm with hm | hm
    · have h := hW.sharedFunctionsOK f hm
      simp only [sharedFunctionOK, Bool.and_eq_true, Bool.or_eq_true, nameUnused_iff] at h
      refine ⟨⟨.inl (by simpa [← Array.any_toList] using h.1.1), h.1.2⟩, h.2, fun hn => ?_⟩
      exact hTen _ hn (by simpa [sharedNames] using .inr ⟨f, by simpa using hm, rfl⟩)
    · obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hsfo f hm
      refine ⟨⟨?_, by simpa using h2⟩, fun hn => ?_, (Tail.nameUnused_iff T _).1 h5⟩
      · rcases h1 with h1 | h1
        · exact .inr h1
        · exact .inl (by simpa [← Array.any_toList] using (hfnH _).1 h1)
      · rw [(henH _).2 hn] at h4; exact Bool.false_ne_true h4.symm
  · rw [Program.extend_typedefs, List.mem_append] at hm
    rw [tyOK_extend]
    rcases hm with hm | hm
    · exact hW.typedefs td hm
    · exact htd td hm
  · rw [count_programVMStatics_extend]
    rw [Program.extend_globals, List.mem_append] at hm
    rcases hm with hm | hm
    · rw [hW.vmStatics g hm hvm, List.count_eq_zero.2 fun hs => ?_]
      have := hvs _ hs
      rw [(hglH _).2 (List.mem_map_of_mem hm)] at this
      exact Bool.false_ne_true this.symm
    · have h1 : T.vmStatics.count g.symbol = 1 := by simpa [hvm] using hvg g hm
      rw [h1, List.count_eq_zero.2 fun hs => ?_]
      have := hTfresh g.symbol (by simp [Tail.symbols, List.mem_map_of_mem hm])
      rw [(hsymH _).2 (by simp [allSymbols, (hV _ hs)])] at this
      exact Bool.false_ne_true this.symm
  · rw [Program.extend_fileAsms, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hW.fileAsms a hm
    · exact hfa a hm

/-- **`WellTyped` of a unit `H.extend T` that adds no named constant**
(`checkTailConsts`), from `HeaderOK t H S`, proved once for the header
program, the tail's facts (`checkTail`) and the judgements of the tail's
objects and functions: the unit pays only for its own declarations. -/
theorem wellTyped_extend {t : Target} {H : Program} {S : HeaderSummary} {T : Tail}
    (hH : HeaderOK t H S) (hT : checkTail t S H T = true) (hc : checkTailConsts T = true)
    (hg : TailGlobalsFrom t H T 0) (hf : TailFunctionsFrom t S H T 0)
    (hsg : TailSharedGlobalsFrom t H T 0) (hsf : TailSharedFunctionsFrom t S H T 0) :
    WellTyped t (H.extend T) := by
  have hT' := hT
  simp only [checkTail, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hT'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTg, hTf⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hT'
  have hx : H ≤ H.extend T := extends_extend (fun g hm => hTg g hm) (fun f hm => hTf f hm)
  have hcx := constsExtend_extend (H := H) hc
  exact wellTyped_extend_of_globals hH hT (fun g hm => (hH.wellTyped.globals g hm).extend hx hcx)
    (fun g hm => (hH.wellTyped.sharedGlobals g hm).extend hx hcx) hg hf hsg hsf

/-! ## Finding the tail (compiled code) -/

/-- Why a declaration of the header program may differ in a unit that
does extend it in the source. -/
def positionsHint : String :=
  "or the recorded positions differ (until issue #402, a position counts bytes from the start of the \
    unit, which names its primary file: the unit's primary file must have a name of the same length as \
    the header program's)"

/-- `u`'s entries after those of `h` in one of the lists, when `h`'s are a
prefix of `u`'s by `same` (which implies equality); otherwise why not. -/
def splitPrefix {α : Type} (what : String) (same : α → α → Bool) (name : α → String) (h u : Array α) :
    Except String (Array α) := do
  if u.size < h.size then
    throw s!"it has fewer {what} than the header program ({u.size}, against {h.size}): does it include the header?"
  for a in h, b in u, i in [0:h.size] do
    unless same a b do
      throw s!"the header program's entry {i} of its {what}{name a} is not the unit's: the unit defines or \
        redeclares it, declares something before the header, {positionsHint}"
  return u.extract h.size u.size

/-- **The tail of `u` on the header program `h`**: `t` such that `u` is
`h.extend t`, when the two have the same target, type tables and
embedder builtins and `h`'s lists are prefixes of `u`'s (the declarations
compared by `same`), and the tail adds no thread-local object and no
undefined weak symbol (the conditions of `extends_extend`); otherwise why
not (it adds or completes a struct, union or enum, defines or redeclares
what the header declares, or adds a thread-local or weak symbol). The embedder freezes `u` as `h.extend t` only when this
gives a tail (and checks the result against `u`). -/
def tailOf? (h u : Program) : Except String Tail := do
  unless h.target == u.target do
    throw s!"its target is '{u.target}', the header program's '{h.target}'"
  unless listSame Composite.same u.composites.toList h.composites.toList do
    throw (if u.composites.size != h.composites.size then
        s!"it adds a struct or union ({u.composites.size} of them, against the header program's \
          {h.composites.size}), which the type tables of the header program do not have"
      else s!"it completes or changes one of the header program's structs or unions, {positionsHint}")
  unless decide (u.enums.toList = h.enums.toList) do
    throw (if u.enums.size != h.enums.size then "it adds an enum, which the header program's type tables do not have"
      else s!"it completes or changes one of the header program's enums, {positionsHint}")
  unless decide (u.builtins.toList = h.builtins.toList) do
    throw "its embedder builtins are not the header program's"
  let named (n : String) : String := s!" ('{n}')"
  let t : Tail := {
    globals := ← splitPrefix "objects" GlobalVar.same (named ·.name) h.globals u.globals
    functions := ← splitPrefix "functions" FunctionDecl.same (named ·.name) h.functions u.functions
    strings := ← splitPrefix "string literals" (fun a b => decide (a = b)) (named ·.symbol) h.strings u.strings
    typedefs := ← splitPrefix "typedefs" (fun a b => a.1 == b.1 && qtSame a.2 b.2) (named ·.1) h.typedefs
      u.typedefs
    fileAsms := ← splitPrefix "file-scope asm statements" (· == ·) (fun _ => "") h.fileAsms u.fileAsms
    pragmas := ← splitPrefix "pragmas" (· == ·) (named ·.text) h.pragmas u.pragmas
    sharedGlobals := ← splitPrefix "other names of objects" GlobalVar.same (named ·.name) h.sharedGlobals
      u.sharedGlobals
    sharedFunctions := ← splitPrefix "other names of functions" FunctionDecl.same (named ·.name)
      h.sharedFunctions u.sharedFunctions
    usedExternals := u.usedExternals }
  -- The conditions of `h ≤ h.extend t` (`extends_extend`) on the tail.
  if let some g := t.globals.find? (·.threadLocal) then
    throw s!"it adds the thread-local object '{g.name}', which a unit on a header program cannot (Check.extends_extend)"
  if let some g := t.globals.find? weakGlobal then
    throw s!"it adds the undefined weak object '{g.name}', which a unit on a header program cannot (Check.extends_extend)"
  if let some f := t.functions.find? weakFunction then
    throw s!"it adds the undefined weak function '{f.name}', which a unit on a header program cannot (Check.extends_extend)"
  return t

end Check

end LeanCFrontend
