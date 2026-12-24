/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program
import LeanCFrontend.Ast.TypeMemo

/-!
# Equality of programs, linear on shared types

The JSON round trip (`JsonCodec.roundTrip`) checks that decoding a
program's encoding gives the program back. The elaborator shares the
components of types, so a type may be exponentially larger as a tree than
in memory (a chain of typedefs, each a pointer to a function taking and
returning the one before, issues #258 and #298), and the decoded program
shares none of its nodes with the original: the derived `BEq` of programs,
which compares types as trees, takes time exponential in the depth of such
a chain.

`progEq` compares two programs field by field, and their types through
`TypeMemo.eqQM`, with one memo of the pairs of type nodes found equal
(`EqMemo`) passed along the whole comparison, so that each pair of nodes
is compared once. Each step returns, with its answer, the proof that a
`true` answer is right (`R`), so that `progEq a b = true` implies `a = b`
(`progEq_sound`).
-/

namespace LeanCFrontend.Ast.ProgramEq

open LeanCFrontend.Ast TypeMemo

deriving instance DecidableEq for EnumInfo, StringData, FileAsm, OuterBound

instance : Inhabited (Squash EqMemo) := ⟨Squash.mk EqMemo.empty⟩

/-- The result of a comparison: its answer, the memo of the pairs of types
compared, and the proof that a `true` answer is right. -/
structure R (P : Prop) where
  ok : Bool
  m : Squash EqMemo
  sound : ok = true → P

namespace R

/-- No. -/
@[inline] def no {P : Prop} (m : Squash EqMemo) : R P := ⟨false, m, fun h => by cases h⟩

instance {P : Prop} : Inhabited (R P) := ⟨no default⟩

/-- Whether `P` holds, decided directly. -/
@[inline] def dec (P : Prop) [Decidable P] (m : Squash EqMemo) : R P :=
  ⟨decide P, m, of_decide_eq_true⟩

/-- `r`, and then (when it holds) `k`, with the memo `r` returns. -/
@[inline] def and {P Q : Prop} (r : R P) (k : Squash EqMemo → R Q) : R (P ∧ Q) :=
  if h : r.ok = true then
    let s := k r.m
    ⟨s.ok, s.m, fun hs => ⟨r.sound h, s.sound hs⟩⟩
  else no r.m

/-- `r`, for a consequence of what it decides. -/
@[inline] def imp {P Q : Prop} (r : R P) (h : P → Q) : R Q := ⟨r.ok, r.m, fun e => h (r.sound e)⟩

end R

/-- Types, through the memo of pairs of type nodes (`TypeMemo.eqQM`). -/
@[inline] def eqQ (m : Squash EqMemo) (a b : QualType) : R (a = b) :=
  let r := eqQM m a b
  ⟨r.1.1, r.1.2, r.2.1⟩

/-- Function types, as the function types they are the types of. -/
def eqF (m : Squash EqMemo) (f g : FunType) : R (f = g) :=
  (eqQ m (.mk (.function f) {} none) (.mk (.function g) {} none)).imp (by intro h; simp_all)

/-- The elements of `xs` and `ys` from index `i` on, pairwise, in a loop
(so that a long array, such as a block of many statements, takes no
native stack), given that those before `i` are equal. -/
def eqArrFrom {α : Type} (f : Squash EqMemo → (a b : α) → R (a = b)) (xs ys : Array α)
    (hs : xs.size = ys.size) (i : Nat) (m : Squash EqMemo)
    (acc : ∀ j, j < i → ∀ hx : j < xs.size, xs[j] = ys[j]'(hs ▸ hx)) : R (xs = ys) :=
  if hi : i < xs.size then
    let r := f m xs[i] ys[i]
    if hr : r.ok = true then
      eqArrFrom f xs ys hs (i + 1) r.m fun j hj hx =>
        if hji : j < i then acc j hji hx
        else by
          have : j = i := by omega
          subst this; exact r.sound hr
    else R.no r.m
  else ⟨true, m, fun _ => Array.ext hs fun j hx _ => acc j (by omega) hx⟩
termination_by xs.size - i

/-- Arrays, element by element (`eqArrFrom`). -/
@[inline] def eqArr {α : Type} (f : Squash EqMemo → (a b : α) → R (a = b)) (m : Squash EqMemo)
    (xs ys : Array α) : R (xs = ys) :=
  if hs : xs.size = ys.size then eqArrFrom f xs ys hs 0 m fun _ hj _ => absurd hj (Nat.not_lt_zero _)
  else R.no m

def eqOpt {α : Type} (f : Squash EqMemo → (a b : α) → R (a = b)) (m : Squash EqMemo) :
    (a b : Option α) → R (a = b)
  | none, none => ⟨true, m, fun _ => rfl⟩
  | some a, some b => (f m a b).imp (by intro h; simp_all)
  | none, some _ | some _, none => R.no m

def eqRMW (m : Squash EqMemo) : (a b : AtomicRMWOp) → R (a = b)
  | .arith op k ct tc fc fa, .arith op' k' ct' tc' fc' fa' =>
    ((R.dec (op = op' ∧ k = k' ∧ tc = tc' ∧ fc = fc' ∧ fa = fa') m).and (eqQ · ct ct')).imp
      (by intro h; simp_all)
  | .nand k ct tc fc, .nand k' ct' tc' fc' =>
    ((R.dec (k = k' ∧ tc = tc' ∧ fc = fc') m).and (eqQ · ct ct')).imp (by intro h; simp_all)
  | .ptrAdd n s a, .ptrAdd n' s' a' =>
    (R.dec (n = n' ∧ s = s' ∧ a = a') m).imp (by intro h; simp_all)
  | .intPtrAdd n fc, .intPtrAdd n' fc' =>
    (R.dec (n = n' ∧ fc = fc') m).imp (by intro h; simp_all)
  | _, _ => R.no m

mutual
partial def eqE (m : Squash EqMemo) : (a b : Expr) → R (a = b)
  | .mk n t c l, .mk n' t' c' l' =>
    (((R.dec (c = c' ∧ l = l') m).and (eqQ · t t')).and (eqN · n n')).imp (by intro h; simp_all)

partial def eqN (m : Squash EqMemo) : (a b : ExprNode) → R (a = b)
  | .var v, .var v' => (R.dec (v = v') m).imp (by intro h; simp_all)
  | .intConst v, .intConst v' => (R.dec (v = v') m).imp (by intro h; simp_all)
  | .floatConst v, .floatConst v' => (R.dec (v = v') m).imp (by intro h; simp_all)
  | .complexConst a b, .complexConst a' b' => (R.dec (a = a' ∧ b = b') m).imp (by intro h; simp_all)
  | .stringLit s, .stringLit s' => (R.dec (s = s') m).imp (by intro h; simp_all)
  | .sizeofType t v e, .sizeofType t' v' e' =>
    ((R.dec (v = v' ∧ e = e') m).and (eqQ · t t')).imp (by intro h; simp_all)
  | .alignofType t v e, .alignofType t' v' e' =>
    ((R.dec (v = v' ∧ e = e') m).and (eqQ · t t')).imp (by intro h; simp_all)
  | .vlaSizeof t x, .vlaSizeof t' x' =>
    ((eqQ m t t').and (eqE · x x')).imp (by intro h; simp_all)
  | .vlaBoundExpr b x r, .vlaBoundExpr b' x' r' =>
    (((R.dec (b = b') m).and (eqE · x x')).and (eqE · r r')).imp (by intro h; simp_all)
  | .conv k x c f r, .conv k' x' c' f' r' =>
    ((R.dec (k = k' ∧ c = c' ∧ f = f' ∧ r = r') m).and (eqE · x x')).imp (by intro h; simp_all)
  | .unary op k x, .unary op' k' x' =>
    ((R.dec (op = op' ∧ k = k') m).and (eqE · x x')).imp (by intro h; simp_all)
  | .logNot x, .logNot x' => (eqE m x x').imp (by intro h; simp_all)
  | .arith op k a b f, .arith op' k' a' b' f' =>
    (((R.dec (op = op' ∧ k = k' ∧ f = f') m).and (eqE · a a')).and (eqE · b b')).imp
      (by intro h; simp_all)
  | .cmp op k a b f, .cmp op' k' a' b' f' =>
    (((R.dec (op = op' ∧ k = k' ∧ f = f') m).and (eqE · a a')).and (eqE · b b')).imp
      (by intro h; simp_all)
  | .ptrAdd a i n s, .ptrAdd a' i' n' s' =>
    (((R.dec (n = n' ∧ s = s') m).and (eqE · a a')).and (eqE · i i')).imp (by intro h; simp_all)
  | .ptrDiff a b n, .ptrDiff a' b' n' =>
    (((R.dec (n = n') m).and (eqE · a a')).and (eqE · b b')).imp (by intro h; simp_all)
  | .vmPtrAdd a i n s, .vmPtrAdd a' i' n' s' =>
    ((((R.dec (s = s') m).and (eqE · a a')).and (eqE · i i')).and (eqE · n n')).imp
      (by intro h; simp_all)
  | .vmPtrDiff a b n, .vmPtrDiff a' b' n' =>
    (((eqE m a a').and (eqE · b b')).and (eqE · n n')).imp (by intro h; simp_all)
  | .logAnd a b, .logAnd a' b' => ((eqE m a a').and (eqE · b b')).imp (by intro h; simp_all)
  | .logOr a b, .logOr a' b' => ((eqE m a a').and (eqE · b b')).imp (by intro h; simp_all)
  | .cond c t e, .cond c' t' e' =>
    (((eqE m c c').and (eqE · t t')).and (eqE · e e')).imp (by intro h; simp_all)
  | .comma a b, .comma a' b' => ((eqE m a a').and (eqE · b b')).imp (by intro h; simp_all)
  | .deref x s, .deref x' s' => ((R.dec (s = s') m).and (eqE · x x')).imp (by intro h; simp_all)
  | .addrOf x, .addrOf x' => (eqE m x x').imp (by intro h; simp_all)
  | .labelAddr f l, .labelAddr f' l' => (R.dec (f = f' ∧ l = l') m).imp (by intro h; simp_all)
  | .member x c i, .member x' c' i' =>
    ((R.dec (c = c' ∧ i = i') m).and (eqE · x x')).imp (by intro h; simp_all)
  | .bitField x c i, .bitField x' c' i' =>
    ((R.dec (c = c' ∧ i = i') m).and (eqE · x x')).imp (by intro h; simp_all)
  | .complexPart im x, .complexPart im' x' =>
    ((R.dec (im = im') m).and (eqE · x x')).imp (by intro h; simp_all)
  | .assign a b, .assign a' b' => ((eqE m a a').and (eqE · b b')).imp (by intro h; simp_all)
  | .compoundAssign op k a b ct tc fc f, .compoundAssign op' k' a' b' ct' tc' fc' f' =>
    ((((R.dec (op = op' ∧ k = k' ∧ tc = tc' ∧ fc = fc' ∧ f = f') m).and (eqQ · ct ct')).and
      (eqE · a a')).and (eqE · b b')).imp (by intro h; simp_all)
  | .ptrCompoundAssign a i n s, .ptrCompoundAssign a' i' n' s' =>
    (((R.dec (n = n' ∧ s = s') m).and (eqE · a a')).and (eqE · i i')).imp (by intro h; simp_all)
  | .intPtrAddAssign a p n c, .intPtrAddAssign a' p' n' c' =>
    (((R.dec (n = n' ∧ c = c') m).and (eqE · a a')).and (eqE · p p')).imp (by intro h; simp_all)
  | .incDec pre inc a k ct f, .incDec pre' inc' a' k' ct' f' =>
    (((R.dec (pre = pre' ∧ inc = inc' ∧ k = k' ∧ f = f') m).and (eqQ · ct ct')).and (eqE · a a')).imp
      (by intro h; simp_all)
  | .ptrIncDec pre inc a n, .ptrIncDec pre' inc' a' n' =>
    ((R.dec (pre = pre' ∧ inc = inc' ∧ n = n') m).and (eqE · a a')).imp (by intro h; simp_all)
  | .vmPtrCompoundAssign a i n s, .vmPtrCompoundAssign a' i' n' s' =>
    ((((R.dec (s = s') m).and (eqE · a a')).and (eqE · i i')).and (eqE · n n')).imp
      (by intro h; simp_all)
  | .vmPtrIncDec pre inc a n, .vmPtrIncDec pre' inc' a' n' =>
    (((R.dec (pre = pre' ∧ inc = inc') m).and (eqE · a a')).and (eqE · n n')).imp
      (by intro h; simp_all)
  | .call f as ft g, .call f' as' ft' g' =>
    ((((R.dec (g = g') m).and (eqF · ft ft')).and (eqE · f f')).and (eqArr eqE · as as')).imp
      (by intro h; simp_all)
  | .builtin b as n f, .builtin b' as' n' f' =>
    ((R.dec (b = b' ∧ n = n' ∧ f = f') m).and (eqArr eqE · as as')).imp (by intro h; simp_all)
  | .vaArg x, .vaArg x' => (eqE m x x').imp (by intro h; simp_all)
  | .compoundLit n s, .compoundLit n' s' =>
    ((R.dec (n = n') m).and (eqArr eqI · s s')).imp (by intro h; simp_all)
  | .stmtExpr ls b v, .stmtExpr ls' b' v' =>
    (((R.dec (ls = ls') m).and (eqArr eqS · b b')).and (eqOpt eqE · v v')).imp (by intro h; simp_all)
  | .atomicLoad x o b, .atomicLoad x' o' b' =>
    ((R.dec (o = o' ∧ b = b') m).and (eqE · x x')).imp (by intro h; simp_all)
  | .atomicStore x v o b, .atomicStore x' v' o' b' =>
    (((R.dec (o = o' ∧ b = b') m).and (eqE · x x')).and (eqE · v v')).imp (by intro h; simp_all)
  | .atomicExchange x v o b, .atomicExchange x' v' o' b' =>
    (((R.dec (o = o' ∧ b = b') m).and (eqE · x x')).and (eqE · v v')).imp (by intro h; simp_all)
  | .atomicRMW op x v old o, .atomicRMW op' x' v' old' o' =>
    ((((R.dec (old = old' ∧ o = o') m).and (eqRMW · op op')).and (eqE · x x')).and (eqE · v v')).imp
      (by intro h; simp_all)
  | .atomicCompareExchange x e d w s f b wb, .atomicCompareExchange x' e' d' w' s' f' b' wb' =>
    ((((R.dec (w = w' ∧ s = s' ∧ f = f' ∧ b = b' ∧ wb = wb') m).and (eqE · x x')).and (eqE · e e')).and
      (eqE · d d')).imp (by intro h; simp_all)
  | .atomicFence o, .atomicFence o' => (R.dec (o = o') m).imp (by intro h; simp_all)
  | .atomicSignalFence o, .atomicSignalFence o' => (R.dec (o = o') m).imp (by intro h; simp_all)
  | _, _ => R.no m

partial def eqI (m : Squash EqMemo) : (a b : InitStep) → R (a = b)
  | .store p v, .store p' v' => ((R.dec (p = p') m).and (eqE · v v')).imp (by intro h; simp_all)
  | .zero p, .zero p' => (R.dec (p = p') m).imp (by intro h; simp_all)
  | .string p u n, .string p' u' n' => (R.dec (p = p' ∧ u = u' ∧ n = n') m).imp (by intro h; simp_all)
  | _, _ => R.no m

partial def eqS (m : Squash EqMemo) : (a b : Stmt) → R (a = b)
  | .expr e, .expr e' => (eqE m e e').imp (by intro h; simp_all)
  | .init n s, .init n' s' => ((R.dec (n = n') m).and (eqArr eqI · s s')).imp (by intro h; simp_all)
  | .block ls b, .block ls' b' =>
    ((R.dec (ls = ls') m).and (eqArr eqS · b b')).imp (by intro h; simp_all)
  | .ite c t e, .ite c' t' e' =>
    (((eqE m c c').and (eqS · t t')).and (eqS · e e')).imp (by intro h; simp_all)
  | .while c b, .while c' b' => ((eqE m c c').and (eqS · b b')).imp (by intro h; simp_all)
  | .doWhile b c, .doWhile b' c' => ((eqS m b b').and (eqE · c c')).imp (by intro h; simp_all)
  | .«for» c s b i, .«for» c' s' b' i' =>
    ((((R.dec (i = i') m).and (eqOpt eqE · c c')).and (eqOpt eqE · s s')).and (eqS · b b')).imp
      (by intro h; simp_all)
  | .switch e b, .switch e' b' => ((eqE m e e').and (eqS · b b')).imp (by intro h; simp_all)
  | .case lo hi s, .case lo' hi' s' =>
    ((R.dec (lo = lo' ∧ hi = hi') m).and (eqS · s s')).imp (by intro h; simp_all)
  | .default s, .default s' => (eqS m s s').imp (by intro h; simp_all)
  | .label n s, .label n' s' => ((R.dec (n = n') m).and (eqS · s s')).imp (by intro h; simp_all)
  | .goto n, .goto n' => (R.dec (n = n') m).imp (by intro h; simp_all)
  | .computedGoto e, .computedGoto e' => (eqE m e e').imp (by intro h; simp_all)
  | .«break», .«break» => ⟨true, m, fun _ => rfl⟩
  | .«continue», .«continue» => ⟨true, m, fun _ => rfl⟩
  | .ret e, .ret e' => (eqOpt eqE m e e').imp (by intro h; simp_all)
  | .null, .null => ⟨true, m, fun _ => rfl⟩
  | .vlaBound b e, .vlaBound b' e' => ((R.dec (b = b') m).and (eqE · e e')).imp (by intro h; simp_all)
  | .vlaAlloc n e a, .vlaAlloc n' e' a' =>
    ((R.dec (n = n' ∧ a = a') m).and (eqE · e e')).imp (by intro h; simp_all)
  | .vlaFree ns, .vlaFree ns' => (R.dec (ns = ns') m).imp (by intro h; simp_all)
  | .vlaExit ns j, .vlaExit ns' j' => ((R.dec (ns = ns') m).and (eqS · j j')).imp (by intro h; simp_all)
  | .vmDecl n, .vmDecl n' => (R.dec (n = n') m).imp (by intro h; simp_all)
  | .vmStatic s t, .vmStatic s' t' => ((R.dec (s = s') m).and (eqQ · t t')).imp (by intro h; simp_all)
  | .asm i os is, .asm i' os' is' =>
    (((R.dec (i = i') m).and (eqArr eqE · os os')).and (eqArr eqE · is is')).imp (by intro h; simp_all)
  | .pragma d, .pragma d' => (R.dec (d = d') m).imp (by intro h; simp_all)
  | _, _ => R.no m
end

partial def eqSI (m : Squash EqMemo) : (a b : StaticInit) → R (a = b)
  | .scalar e, .scalar e' => (eqE m e e').imp (by intro h; simp_all)
  | .array es, .array es' => (eqArr eqSI m es es').imp (by intro h; simp_all)
  | .string us, .string us' => (R.dec (us = us') m).imp (by intro h; simp_all)
  | .struct es, .struct es' => (eqArr eqSI m es es').imp (by intro h; simp_all)
  | .union i v, .union i' v' => ((R.dec (i = i') m).and (eqSI · v v')).imp (by intro h; simp_all)
  | .zero, .zero => ⟨true, m, fun _ => rfl⟩
  | _, _ => R.no m

def eqLocal (m : Squash EqMemo) : (a b : LocalVar) → R (a = b)
  | ⟨n, s, t, al, ea, l, r, nr⟩, ⟨n', s', t', al', ea', l', r', nr'⟩ =>
    ((R.dec (n = n' ∧ s = s' ∧ al = al' ∧ ea = ea' ∧ l = l' ∧ r = r' ∧ nr = nr') m).and (eqQ · t t')).imp
      (by intro h; simp_all)

def eqMember (m : Squash EqMemo) : (a b : Member) → R (a = b)
  | ⟨n, t, o, bf, al, as, ga, dr⟩, ⟨n', t', o', bf', al', as', ga', dr'⟩ =>
    ((R.dec (n = n' ∧ o = o' ∧ bf = bf' ∧ al = al' ∧ as = as' ∧ ga = ga' ∧ dr = dr') m).and (eqQ · t t')).imp
      (by intro h; simp_all)

def eqComposite (m : Squash EqMemo) : (a b : Composite) → R (a = b)
  | ⟨t, u, ms, s, al, c, f, p, fs, inf, dr, tu, ma, lf, lc⟩,
    ⟨t', u', ms', s', al', c', f', p', fs', inf', dr', tu', ma', lf', lc'⟩ =>
    ((R.dec (t = t' ∧ u = u' ∧ s = s' ∧ al = al' ∧ c = c' ∧ f = f' ∧ p = p' ∧ fs = fs' ∧ inf = inf' ∧ dr = dr' ∧ tu = tu' ∧ ma = ma' ∧ lf = lf' ∧ lc = lc') m).and
      (eqArr eqMember · ms ms')).imp (by intro h; simp_all)

def eqGlobalInit (m : Squash EqMemo) : (a b : GlobalInit) → R (a = b)
  | ⟨t, fl, ff, fc⟩, ⟨t', fl', ff', fc'⟩ =>
    ((R.dec (fl = fl' ∧ ff = ff' ∧ fc = fc') m).and (eqSI · t t')).imp (by intro h; simp_all)

def eqGlobal (m : Squash EqMemo) : (a b : GlobalVar) → R (a = b)
  | ⟨n, s, t, lk, st, tl, tm, al, ea, atr, i, ro, l, ol, dl, c, nc, lo, oa⟩,
    ⟨n', s', t', lk', st', tl', tm', al', ea', atr', i', ro', l', ol', dl', c', nc', lo', oa'⟩ =>
    (((R.dec (n = n' ∧ s = s' ∧ lk = lk' ∧ st = st' ∧ tl = tl' ∧ tm = tm' ∧ al = al' ∧ ea = ea' ∧ atr = atr' ∧ ro = ro' ∧ l = l' ∧ ol = ol' ∧ dl = dl' ∧ c = c' ∧ nc = nc' ∧ lo = lo' ∧ oa = oa') m).and
      (eqQ · t t')).and (eqOpt eqGlobalInit · i i')).imp (by intro h; simp_all)

def eqParam (m : Squash EqMemo) : (a b : Param) → R (a = b)
  | ⟨v, i, f, ob⟩, ⟨v', i', f', ob'⟩ =>
    (((R.dec (f = f' ∧ ob = ob') m).and (eqQ · i i')).and (eqLocal · v v')).imp (by intro h; simp_all)

def eqBody (m : Squash EqMemo) : (a b : FunctionBody) → R (a = b)
  | ⟨ps, ls, k, b⟩, ⟨ps', ls', k', b'⟩ =>
    ((((R.dec (k = k') m).and (eqArr eqParam · ps ps')).and (eqArr eqLocal · ls ls')).and
      (eqS · b b')).imp (by intro h; simp_all)

def eqFunction (m : Squash EqMemo) : (a b : FunctionDecl) → R (a = b)
  | ⟨n, s, t, lk, d, il, nr, ai, ni, atr, b, al, l, ol, dl, oa, tq⟩,
    ⟨n', s', t', lk', d', il', nr', ai', ni', atr', b', al', l', ol', dl', oa', tq'⟩ =>
    (((R.dec (n = n' ∧ s = s' ∧ lk = lk' ∧ d = d' ∧ il = il' ∧ nr = nr' ∧ ai = ai' ∧ ni = ni' ∧ atr = atr' ∧ al = al' ∧ l = l' ∧ ol = ol' ∧ dl = dl' ∧ oa = oa' ∧ tq = tq') m).and
      (eqF · t t')).and (eqOpt eqBody · b b')).imp (by intro h; simp_all)

def eqTypedef (m : Squash EqMemo) : (a b : String × QualType) → R (a = b)
  | (n, t), (n', t') => ((R.dec (n = n') m).and (eqQ · t t')).imp (by intro h; simp_all)

def eqProgram (m : Squash EqMemo) : (a b : Program) → R (a = b)
  | ⟨t, cs, es, gs, fs, ss, tds, as, bs, ps, sg, sf, ue, sc⟩, ⟨t', cs', es', gs', fs', ss', tds', as', bs', ps', sg', sf', ue', sc'⟩ =>
    (((((((R.dec (t = t' ∧ es = es' ∧ ss = ss' ∧ as = as' ∧ bs = bs' ∧ ps = ps' ∧ ue = ue' ∧ sc = sc') m).and
      (eqArr eqComposite · cs cs')).and (eqArr eqTypedef · tds tds')).and
      (eqArr eqGlobal · gs gs')).and (eqArr eqGlobal · sg sg')).and
      (eqArr eqFunction · fs fs')).and (eqArr eqFunction · sf sf')).imp (by intro h; simp_all)

/-- Whether two programs are equal, in time linear in their sizes in
memory (`progEq_sound`). -/
def progEq (a b : Program) : Bool := (eqProgram default a b).ok

theorem progEq_sound {a b : Program} (h : progEq a b = true) : a = b := (eqProgram default a b).sound h

end LeanCFrontend.Ast.ProgramEq
