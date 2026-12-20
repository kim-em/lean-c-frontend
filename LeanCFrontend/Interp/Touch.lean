/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Ast.Program

/-!
# The interpreter: which unsequenced accesses are to the same scalar object

C17 6.5p2 makes two unsequenced accesses undefined only when they are to
the same scalar object and one of them is a side effect. The interpreter
decides "the same scalar object" by the rule of lean-verified-c-compiler's
C semantics (`Touch.Same` in `VerifiedCCSpec/C/Expr.lean`), so that the
interpreter, the oracle of that compiler's differential tests, and the
compiler's semantics agree. The rule is that of the compiler's commit
`ddef91282`: the byte rule of its PR #192 (`Touch.repr`), the complex
clauses of its PR #167 (`TouchKind`) and the bit-level bit-field
footprints of its PR #217. See `docs/INTERP.md`, *Sequencing*; where the
interpreter is deliberately stricter, *Stricter than the compiler*.

The classification of lvalues (`lvRepr`, `isPartLv` and their helpers) is
ported from that commit close to line for line; both projects work on this
frontend's `Ast.Expr`. Keep the two in step: `tests/interp/touch_rule.sh`
lists the compiler commit and the definitions compared.
-/

namespace LeanCFrontend.Interp

open Ast

/-! ## Representation accesses (`Touch.repr`) -/

/-- A pointer conversion from `src` to `dst` between pointers to the
same integer type, or the same structure or union, that changes only its
qualifiers: the result points to the same object as the operand, with
the same type (6.3.2.3p2). Any other conversion is treated as possibly
changing the type. -/
def qualOnlyPtrConv (src dst : QualType) : Bool :=
  match src.ty, dst.ty with
  | .pointer (.mk (.int a) _ _), .pointer (.mk (.int b) _ _) => decide (a = b)
  | .pointer (.mk (.composite a) _ _), .pointer (.mk (.composite b) _ _) => decide (a = b)
  | _, _ => false

/-- Whether a pointer conversion to `dst` of the pointer `x` changes only
qualifiers once the chain of conversions `x` ends is followed back to
where it starts: through pointer conversions and identity casts, the right
operands of comma expressions and assignments, both arms of a
conditional, `&*q` and `q + 0`. -/
def ptrConvQualOnly (dst : QualType) : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. => ptrConvQualOnly dst x
  | .mk (.conv .cast x _ _ _) .. => ptrConvQualOnly dst x
  | .mk (.comma _ r) .. => ptrConvQualOnly dst r
  | .mk (.assign _ r) .. => ptrConvQualOnly dst r
  | .mk (.cond _ t e) .. => ptrConvQualOnly dst t && ptrConvQualOnly dst e
  | .mk (.addrOf (.mk (.deref q _) ..)) .. => ptrConvQualOnly dst q
  | .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => ptrConvQualOnly dst q
  | e => qualOnlyPtrConv e.ty dst

mutual
/-- Whether the pointer `q` is, syntactically, a conversion of a pointer to
another type (`(union U *)&x`), through identity casts, conditionals,
comma expressions, `vlaBoundExpr`, pointer arithmetic and assignments, or
the address or decay of an lvalue whose structure or union is reached
through one (`memberBaseCast`). -/
def ptrCast : Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) ty .. => !ptrConvQualOnly ty x || ptrCastBase x
  | .mk (.conv .cast x _ _ _) .. => ptrCast x
  | .mk (.conv .intToPointer _ _ _ _) .. => true
  | .mk (.cond _ t e) .. => ptrCast t || ptrCast e
  | .mk (.comma _ r) .. => ptrCast r
  | .mk (.vlaBoundExpr _ _ r) .. => ptrCast r
  | .mk (.ptrAdd q _ _ _) .. => ptrCast q
  | .mk (.assign _ r) .. => ptrCast r
  | .mk (.addrOf a) .. => memberBaseCast a
  | .mk (.conv .arrayDecay a _ _ _) .. => memberBaseCast a
  | _ => false

/-- `ptrCast` of the starts of the chain `q` (as `ptrConvQualOnly`
follows it), structurally. -/
def ptrCastBase : Expr → Bool
  | .mk (.conv .pointerToPointer x' _ _ _) .. => ptrCastBase x'
  | .mk (.conv .cast x' _ _ _) .. => ptrCastBase x'
  | .mk (.conv .intToPointer _ _ _ _) .. => true
  | .mk (.cond _ t' e') .. => ptrCastBase t' || ptrCastBase e'
  | .mk (.comma _ r') .. => ptrCastBase r'
  | .mk (.ptrAdd q' (.mk (.intConst 0) ..) _ _) .. => ptrCastBase q'
  | .mk (.ptrAdd q' _ _ _) .. => ptrCast q'
  | .mk (.assign _ r') .. => ptrCastBase r'
  | .mk (.addrOf (.mk (.deref q' _) ..)) .. => ptrCastBase q'
  | .mk (.addrOf a') .. => memberBaseCast a'
  | .mk (.conv .arrayDecay a' _ _ _) .. => memberBaseCast a'
  | _ => false

/-- Whether the lvalue `e`, or the structure or union a member access goes
through, is reached through a pointer conversion (`((union U *)&x)->c`):
the access is then taken as one that may be to the representation of
whatever object the bytes belong to. -/
def memberBaseCast : Expr → Bool
  | .mk (.member e ..) .. => memberBaseCast e
  | .mk (.deref q _) .. => ptrCast q
  | _ => false
end

mutual
/-- Whether an access through the lvalue `e` may be an access to the
representation of an object of another type (`Touch.repr`): it is not
known, from the syntax, to designate a declared object. A variable, a
compound literal, a member access (unless its structure or union is
reached through a converted pointer, `memberBaseCast`), an element of an
array one of these designates (`u.b[1]`, `*u.b`) and `*&e` are not
flagged (C17 6.5.1p2, 6.5.2.5p4, 6.5.2.3p3, p4, 6.5.2.1p2, 6.5.3.2p3).
Any other lvalue is: a dereferenced pointer (`*(unsigned char *)&x`,
6.3.2.3p7, 6.5p7), and the rest, conservatively. -/
def lvRepr : Expr → Bool
  | .mk (.var _) .. | .mk (.compoundLit ..) .. => false
  | .mk (.member e ..) .. => memberBaseCast e
  | .mk (.deref q _) .. => elemRepr q
  | _ => true

/-- `lvRepr` of `*q`: false when `q` is the address of an lvalue that
`lvRepr` does not flag, points into an array designated by one
(`arrRepr`), or is a conditional whose two arms are such pointers, a comma
expression or assignment whose right operand is one, a conversion of one
that changes only qualifiers or nothing, or one plus the constant 0. -/
def elemRepr : Expr → Bool
  | .mk (.addrOf a) .. => lvRepr a
  | .mk (.cond _ t e) .. => elemRepr t || elemRepr e
  | .mk (.comma _ r) .. => elemRepr r
  | .mk (.assign _ r) .. => elemRepr r
  | .mk (.vlaBoundExpr _ _ r) .. => elemRepr r
  | .mk (.conv .pointerToPointer x _ _ _) ty .. => !ptrConvQualOnly ty x || elemReprBase x
  | .mk (.conv .cast x _ _ _) .. => elemRepr x
  | .mk (.conv .arrayDecay a _ _ _) .. => lvRepr a
  | .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => elemRepr q
  | .mk (.ptrAdd q _ _ _) .. => arrRepr q
  | _ => true

/-- `elemRepr` of the starts of the chain `q`, structurally (as
`ptrCastBase`). -/
def elemReprBase : Expr → Bool
  | .mk (.conv .pointerToPointer x' _ _ _) .. => elemReprBase x'
  | .mk (.conv .cast x' _ _ _) .. => elemReprBase x'
  | .mk (.addrOf (.mk (.deref q' _) ..)) .. => elemReprBase q'
  | .mk (.addrOf a') .. => lvRepr a'
  | .mk (.cond _ t' e') .. => elemReprBase t' || elemReprBase e'
  | .mk (.comma _ r') .. => elemReprBase r'
  | .mk (.assign _ r') .. => elemReprBase r'
  | .mk (.conv .arrayDecay a' _ _ _) .. => lvRepr a'
  | .mk (.ptrAdd q' (.mk (.intConst 0) ..) _ _) .. => elemReprBase q'
  | .mk (.ptrAdd q' _ _ _) .. => arrRepr q'
  | _ => true

/-- False when the pointer `q` points into an array designated by an
lvalue that `lvRepr` does not flag: its decay, plus an index, or the
address of such an element, through conditionals, comma expressions,
assignments, qualifier-only conversions and identity casts. An index added
to the address of a non-array (`&g.c + 1`) is flagged. -/
def arrRepr : Expr → Bool
  | .mk (.conv .arrayDecay a _ _ _) .. => lvRepr a
  | .mk (.ptrAdd q _ _ _) .. => arrRepr q
  | .mk (.addrOf (.mk (.deref q _) ..)) .. => arrRepr q
  | .mk (.cond _ t e) .. => arrRepr t || arrRepr e
  | .mk (.comma _ r) .. => arrRepr r
  | .mk (.assign _ r) .. => arrRepr r
  | .mk (.vlaBoundExpr _ _ r) .. => arrRepr r
  | .mk (.conv .pointerToPointer x _ _ _) ty .. => !ptrConvQualOnly ty x || arrReprBase x
  | .mk (.conv .cast x _ _ _) .. => arrRepr x
  | _ => true

/-- `arrRepr` of the starts of the chain `q`, structurally (as
`ptrCastBase`). -/
def arrReprBase : Expr → Bool
  | .mk (.conv .pointerToPointer x' _ _ _) .. => arrReprBase x'
  | .mk (.conv .cast x' _ _ _) .. => arrReprBase x'
  | .mk (.conv .arrayDecay a' _ _ _) .. => lvRepr a'
  | .mk (.ptrAdd q' (.mk (.intConst 0) ..) _ _) .. => arrReprBase q'
  | .mk (.ptrAdd q' _ _ _) .. => arrRepr q'
  | .mk (.addrOf (.mk (.deref q' _) ..)) .. => arrReprBase q'
  | .mk (.cond _ t' e') .. => arrReprBase t' || arrReprBase e'
  | .mk (.comma _ r') .. => arrReprBase r'
  | .mk (.assign _ r') .. => arrReprBase r'
  | _ => true
end

/-! ## Parts of complex objects (`TouchKind`) -/

/-- What an access is of: a whole complex object (`whole`, an access of
complex type), a part of one designated by `__real__` or `__imag__`
(`part`, an element of the complex object, 6.2.5p13), or anything else
(`plain`). -/
inductive TouchKind where
  | plain
  | whole
  | part
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A pointer-to-pointer conversion from `src` to `dst` that changes
only the pointed-to type's qualifiers (`(const double *)p`). -/
def ptrQualOnly (src dst : QualType) : Bool :=
  match src.ty, dst.ty with
  | .pointer a, .pointer b => CType.same a.ty b.ty
  | _, _ => false

/-- Whether `e` designates an lvalue that `base` accepts, as an lvalue
(`ptr = false`) or as a pointer to it (`ptr = true`), through the forms
that designate what their operand does: a statement expression whose value
is one, `*p` of such a pointer, and as pointers `&e`, `p + 0`, a cast that
changes only qualifiers or nothing, a comma expression or assignment whose
right operand is one, a conditional both of whose arms are, and the
decayed array `a` plus any index. -/
def lvThrough (base : Expr → Bool) : Bool → Expr → Bool
  | false, .mk (.stmtExpr _ _ (some v)) _ _ _ => lvThrough base false v
  | false, .mk (.deref p _) _ _ _ => lvThrough base true p
  | false, e => base e
  | true, .mk (.stmtExpr _ _ (some v)) _ _ _ => lvThrough base true v
  | true, .mk (.addrOf v) _ _ _ => lvThrough base false v
  | true, .mk (.ptrAdd (.mk (.conv .arrayDecay a _ _ _) _ _ _) _ _ _) _ _ _ => lvThrough base false a
  | true, .mk (.ptrAdd q (.mk (.intConst 0) _ _ _) _ _) _ _ _ => lvThrough base true q
  | true, .mk (.conv .pointerToPointer x _ _ _) ty _ _ => ptrQualOnly x.ty ty && lvThrough base true x
  | true, .mk (.conv .cast x _ _ _) _ _ _ => lvThrough base true x
  | true, .mk (.comma _ r) _ _ _ => lvThrough base true r
  | true, .mk (.vlaBoundExpr _ _ r) _ _ _ => lvThrough base true r
  | true, .mk (.assign _ r) _ _ _ => lvThrough base true r
  | true, .mk (.cond _ t e) _ _ _ => lvThrough base true t && lvThrough base true e
  | true, _ => false

/-- Whether the lvalue `e` designates a part of a complex object:
`__real__` or `__imag__`, through the forms of `lvThrough`. -/
def isPartLv (e : Expr) : Bool :=
  lvThrough (fun | .mk (.complexPart ..) _ _ _ => true | _ => false) false e

/-! ## Footprints and the same scalar object (`Touch.Same`) -/

/-- What a logged access stands for, among the touches of the compiler's
semantics.

- `scalar repr kind`: one touch of the bytes of the access, with
  `Touch.repr` and `Touch.kind`: an access of a scalar through an lvalue.
- `bitField`: a bit-field access, one touch of the field's bits, in a
  space of positions apart from the bytes' (`bfTouch`, PR #217), not a
  representation access.
- `bytes bits`: a touch of each byte of the range as a representation
  (`aggTouches`, `byteWrites`), and, if `bits`, of each bit too (`aggBits`,
  `aggBitWrites`): a whole access of a structure or union, and the bytes
  that a compound literal's zero or string step writes (with bits too in
  the interpreter, which is stricter there than the compiler:
  docs/INTERP.md, *Stricter than the compiler*).
- `wholeArray elem`: a whole complex touch (`.scalar false .whole`) of
  each `elem` bits of the range, kept as one entry: the zero step of an
  array of complex objects (`zeroWrites`). -/
inductive AccessForm where
  | scalar (repr : Bool) (kind : TouchKind)
  | bitField
  | bytes (bits : Bool)
  | wholeArray (elem : Nat)
  deriving BEq, Repr, Inhabited

/-- `Touch.Same` of two byte touches, `[xlo, xhi)` and `[ylo, yhi)` (the
same unit on both sides): the same place and size (and both or neither
whole complex objects), a one-unit representation touch inside the other,
or a whole complex object and a part of it at one of its two halves. -/
def touchSame (xlo xhi : Int) (xr : Bool) (xk : TouchKind) (ylo yhi : Int) (yr : Bool)
    (yk : TouchKind) (unit : Int) : Bool :=
  let xs := xhi - xlo
  let ys := yhi - ylo
  (xlo == ylo && xs == ys && ((xk == .whole) == (yk == .whole))) ||
    (xs == unit && xr && ylo ≤ xlo && xlo < yhi) ||
    (ys == unit && yr && xlo ≤ ylo && ylo < xhi) ||
    (xk == .whole && yk == .part && xs == 2 * ys && (ylo == xlo || ylo == xlo + ys)) ||
    (xk == .part && yk == .whole && ys == 2 * xs && (xlo == ylo || xlo == ylo + xs))

/-- Whether the footprints of two accesses, the bits `[xlo, xhi)` and
`[ylo, yhi)` of one allocation in forms `x` and `y`, have touches that are
to the same scalar object (`Touch.Same`). A `bytes` footprint touches every
byte of its range as a representation, so it meets any access to an
overlapping byte, and with `bits` any bit-field it overlaps; a bit-field's
touch meets only an equal range of bits; scalar touches are compared by
`touchSame`. -/
def AccessForm.same (x : AccessForm) (xlo xhi : Int) (y : AccessForm) (ylo yhi : Int) : Bool :=
  let overlap := xlo < yhi && ylo < xhi
  match x, y with
  | .bytes xb, .bitField => xb && overlap
  | .bitField, .bytes yb => yb && overlap
  | .bytes _, _ | _, .bytes _ => overlap
  | .bitField, .bitField => xlo == ylo && xhi == yhi
  | .bitField, _ | _, .bitField => false
  | .scalar xr xk, .scalar yr yk => touchSame xlo xhi xr xk ylo yhi yr yk 8
  | .wholeArray e, .scalar yr yk => wholeArraySame xlo xhi e ylo yhi yr yk
  | .scalar xr xk, .wholeArray e => wholeArraySame ylo yhi e xlo xhi xr xk
  | .wholeArray e, .wholeArray f =>
    -- Two whole touches are the same object when they have the same place
    -- and size.
    e == f && e > 0 && overlap && (xlo - ylo) % (e : Int) == 0
where
  /-- `touchSame` of some element of the `wholeArray elem` range `[lo, hi)`
  and the scalar touch `[ylo, yhi)`, without expanding the range: the
  element at `ylo` of the same size if `y` is whole, an element holding a
  one-byte representation touch `y`, or an element one of whose halves is
  the part `y`. -/
  wholeArraySame (lo hi : Int) (elem : Nat) (ylo yhi : Int) (yr : Bool) (yk : TouchKind) : Bool :=
    let e : Int := elem
    let ys := yhi - ylo
    e > 0 && lo ≤ ylo && ylo < hi && (
      (yk == .whole && ys == e && (ylo - lo) % e == 0) ||
      (ys == 8 && yr) ||
      (yk == .part && 2 * ys == e && (ylo - lo) % ys == 0))

end LeanCFrontend.Interp
