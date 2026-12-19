/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Target
import LeanCFrontend.Dialect
import LeanCFrontend.Version
import LeanCFrontend.Profile

/-!
# Predefined macros

The macros that describe the target and this frontend. Both preprocessors
start from exactly this list: the external one receives it as `-D` options
after `-undef`, so the host compiler's own target macros never leak in.

The standard macros `__STDC__`, `__STDC_HOSTED__`, `__STDC_VERSION__`,
`__STDC_UTF_16__` and `__STDC_UTF_32__` are listed separately, in
`standardMacros`: the host preprocessor defines them itself and `-undef`
keeps them, so the external preprocessor passes them only where the host's
value differs (see `docs/PREPROCESSING.md`). `__FILE__`, `__LINE__`,
`__DATE__` and `__TIME__` are dynamic and belong to the preprocessor.
-/

namespace LeanCFrontend

/-- A macro definition. `params = none` for an object-like macro. -/
structure MacroDef where
  name : String
  params : Option (List String) := none
  body : String
  deriving DecidableEq, Repr, Inhabited, BEq

namespace MacroDef

/-- The argument of a `-D` option that defines this macro. -/
def toDefineArg (m : MacroDef) : String :=
  let head := match m.params with
    | none => m.name
    | some ps => m.name ++ "(" ++ ", ".intercalate ps ++ ")"
  head ++ "=" ++ m.body

/-- The `#define` line for this macro. -/
def toDirective (m : MacroDef) : String :=
  let head := match m.params with
    | none => m.name
    | some ps => m.name ++ "(" ++ ", ".intercalate ps ++ ")"
  "#define " ++ head ++ (if m.body.isEmpty then "" else " " ++ m.body)

end MacroDef

/-- The standard predefined macros with fixed values (C11 6.10.8.1 and
6.10.8.2, C23 6.10.10.2), whose values this frontend requires in the
dialect `d`. `__STDC_UTF_16__` and `__STDC_UTF_32__` (C11 6.10.8.2) are
defined where the `u` and `U` literals are, so not in `c99`, as in GCC. -/
def standardMacros (d : Dialect) : List MacroDef :=
  [{ name := "__STDC__", body := "1" }, { name := "__STDC_HOSTED__", body := "1" },
   { name := "__STDC_VERSION__", body := s!"{d.stdcVersion}L" }] ++
  (if d.hasUnicodeLiterals then
    [{ name := "__STDC_UTF_16__", body := "1" }, { name := "__STDC_UTF_32__", body := "1" }]
  else [])

/-- Lower-case hexadecimal spelling, as GCC writes its limit macros. -/
def natToHex (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The macro parameters of a floating format, for `<float.h>`. Values are
the decimal spellings of the exact limits, to 36 significant digits. -/
structure FloatMacroParams where
  mantDig : Nat
  dig : Nat
  minExp : Int
  min10Exp : Int
  maxExp : Int
  max10Exp : Int
  decimalDig : Nat
  max : String
  min : String
  epsilon : String
  denormMin : String
  deriving Repr

def FloatFormat.macroParams : FloatFormat → FloatMacroParams
  | .binary32 => {
      mantDig := 24, dig := 6, minExp := -125, min10Exp := -37, maxExp := 128, max10Exp := 38,
      decimalDig := 9,
      max := "3.40282346638528859811704183484516925e+38",
      min := "1.17549435082228750796873653722224568e-38",
      epsilon := "1.19209289550781250000000000000000000e-7",
      denormMin := "1.40129846432481707092372958328991613e-45" }
  | .binary64 => {
      mantDig := 53, dig := 15, minExp := -1021, min10Exp := -307, maxExp := 1024,
      max10Exp := 308, decimalDig := 17,
      max := "1.79769313486231570814527423731704357e+308",
      min := "2.22507385850720138309023271733240406e-308",
      epsilon := "2.22044604925031308084726333618164062e-16",
      denormMin := "4.94065645841246544176568792868221372e-324" }
  | .x87Extended => {
      mantDig := 64, dig := 18, minExp := -16381, min10Exp := -4931, maxExp := 16384,
      max10Exp := 4932, decimalDig := 21,
      max := "1.18973149535723176502126385303097021e+4932",
      min := "3.36210314311209350626267781732175260e-4932",
      epsilon := "1.08420217248550443400745280086994171e-19",
      denormMin := "3.64519953188247460252840593361941982e-4951" }
  | .binary128 => {
      mantDig := 113, dig := 33, minExp := -16381, min10Exp := -4931, maxExp := 16384,
      max10Exp := 4932, decimalDig := 36,
      max := "1.18973149535723176508575932662800702e+4932",
      min := "3.36210314311209350626267781732175260e-4932",
      epsilon := "1.92592994438723585305597794258492732e-34",
      denormMin := "6.47517511943802511092443895822764655e-4966" }

/-- Spell an `Int` the way the limit macros do: negative values are
parenthesised. -/
private def intMacro (i : Int) : String :=
  if i < 0 then s!"({i})" else toString i

/-- The version of GCC that this frontend presents itself as, through
`__GNUC__`, `__GNUC_MINOR__` and `__GNUC_PATCHLEVEL__`. An old version is
chosen deliberately: it keeps glibc away from newer extensions (such as
`_Float128`) that this frontend does not implement. -/
def gnucVersion : Nat × Nat × Nat := (4, 2, 1)

/-- The macro predefined (1) with the setting `Env.minimalMath`
(`--minimal-math`), under which the frontend serves the minimal `<math.h>`
(`Headers.mathMinimal`), for programs to test; it does not select the
header. -/
def minimalMathMacro : String := "__LEAN_C_FRONTEND_MINIMAL_MATH__"

/-- The predefined macros for a target, dialect, feature set and elaboration
profile, in the order they are defined. A profile that rejects variable
length arrays, atomics or complex types adds `__STDC_NO_VLA__`,
`__STDC_NO_ATOMICS__` or `__STDC_NO_COMPLEX__` (C11 6.10.8.3), the last with
`__GCC_IEC_559_COMPLEX` 0 (no Annex G complex arithmetic); one that rejects
atomics also omits GCC's `__GCC_ATOMIC_*_LOCK_FREE`,
`__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` and `__GCC_HAVE_SYNC_COMPARE_AND_SWAP_N`,
which advertise the atomic builtins and types it rejects (the memory orders,
`__ATOMIC_RELAXED` and the rest, stay); and one that
rejects `__int128` omits `__SIZEOF_INT128__`, as GCC does on targets without
it. One that rejects `long double` defines `__LEAN_C_FRONTEND_NO_LONG_DOUBLE__`
(1), for the frontend's `<math.h>`, whose `long double` functions are then
declared and not defined, so that including it is not a use of `long double`
values. One that rejects the libc builtins defines
`__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__` (1), for programs (`__has_builtin`
is then 0 for them, from the profile itself). With `minimalMath` (the
setting `Env.minimalMath`, under which the minimal `<math.h>`,
`Headers.mathMinimal`, is served), `__LEAN_C_FRONTEND_MINIMAL_MATH__` (1). One that rejects Annex F omits `__STDC_IEC_559__` and sets
`__GCC_IEC_559` and `__GCC_IEC_559_COMPLEX` to 0. Rejecting thread-local storage does not define `__STDC_NO_THREADS__`:
that macro says that `<threads.h>` is missing (C11 6.10.8.3), and the header
needs no thread-local storage. -/
def predefinedMacros (t : Target) (d : Dialect) (f : Features := Features.current)
    (p : Profile := {}) (minimalMath : Bool := false) : List MacroDef := Id.run do
  let mut ms : Array MacroDef := #[]
  let obj (n b : String) : MacroDef := { name := n, body := b }
  -- This frontend, and the GCC dialect it accepts.
  let (ga, gb, gc) := gnucVersion
  let (va, vb, vc) := version
  ms := ms ++ #[obj "__LEAN_C_FRONTEND__" "1",
    obj "__LEAN_C_FRONTEND_MAJOR__" (toString va),
    obj "__LEAN_C_FRONTEND_MINOR__" (toString vb),
    obj "__LEAN_C_FRONTEND_PATCHLEVEL__" (toString vc),
    obj "__GNUC__" (toString ga), obj "__GNUC_MINOR__" (toString gb),
    obj "__GNUC_PATCHLEVEL__" (toString gc),
    obj "__VERSION__" s!"\"CFrontend {versionString} (GNU C {ga}.{gb}.{gc} compatible)\"",
    obj "__GNUC_STDC_INLINE__" "1",
    obj "__NO_INLINE__" "1",
    obj "__FINITE_MATH_ONLY__" "0"]
  if !d.gnu then ms := ms.push (obj "__STRICT_ANSI__" "1")
  -- Conditional features (C11 6.10.8.3) and library conformance.
  if !f.vla || p.rejects .vla then ms := ms.push (obj "__STDC_NO_VLA__" "1")
  if !f.atomics || p.rejects .atomics then ms := ms.push (obj "__STDC_NO_ATOMICS__" "1")
  if !f.threads then ms := ms.push (obj "__STDC_NO_THREADS__" "1")
  if p.rejects .complex then ms := ms.push (obj "__STDC_NO_COMPLEX__" "1")
  -- The frontend's own headers then declare, and do not define, the
  -- functions on `long double` values of `<math.h>`.
  if p.rejects .longDouble then ms := ms.push (obj "__LEAN_C_FRONTEND_NO_LONG_DOUBLE__" "1")
  -- For programs: `__has_builtin` follows the profile itself.
  if p.rejects .libcBuiltin then ms := ms.push (obj "__LEAN_C_FRONTEND_NO_LIBC_BUILTINS__" "1")
  -- The frontend's `<math.h>` then defines only `isnan` and `signbit`.
  if minimalMath then ms := ms.push (obj minimalMathMacro "1")
  -- Annex F (IEC 60559), unless the profile rejects the claim: then the
  -- standard macro is not defined, and GCC's macros are 0, so that glibc's
  -- `stdc-predef.h` does not define it either (nor, in C23,
  -- `__STDC_IEC_60559_BFP__` and `__STDC_IEC_60559_COMPLEX__`, which this
  -- list never defines).
  let annexF := !p.rejects .annexF
  if annexF then ms := ms.push (obj "__STDC_IEC_559__" "1")
  ms := ms ++ #[obj "__GCC_IEC_559" (if annexF then "2" else "0"),
    obj "__GCC_IEC_559_COMPLEX" (if p.rejects .complex || !annexF then "0" else "2"),
    obj "__STDC_ISO_10646__" "201706L"]
  -- Architecture and operating system.
  for (n, b) in t.archMacros do ms := ms.push (obj n b)
  if d.gnu then
    for (n, b) in t.gnuOnlyMacros do ms := ms.push (obj n b)
  if t.isLP64 then ms := ms ++ #[obj "_LP64" "1", obj "__LP64__" "1"]
  if !t.charSigned then ms := ms.push (obj "__CHAR_UNSIGNED__" "1")
  ms := ms ++ #[obj "__CHAR_BIT__" "8",
    obj "__BIGGEST_ALIGNMENT__" (toString t.biggestAlignment),
    obj "__ORDER_LITTLE_ENDIAN__" "1234", obj "__ORDER_BIG_ENDIAN__" "4321",
    obj "__ORDER_PDP_ENDIAN__" "3412"]
  let order := match t.byteOrder with
    | .little => "__ORDER_LITTLE_ENDIAN__"
    | .big => "__ORDER_BIG_ENDIAN__"
  ms := ms ++ #[obj "__BYTE_ORDER__" order, obj "__FLOAT_WORD_ORDER__" order,
    obj "__USER_LABEL_PREFIX__" "", obj "__REGISTER_PREFIX__" ""]
  -- Sizes.
  let sz (k : IntKind) := toString (t.intLayout k).size
  ms := ms ++ #[obj "__SIZEOF_SHORT__" (sz .short), obj "__SIZEOF_INT__" (sz .int),
    obj "__SIZEOF_LONG__" (sz .long), obj "__SIZEOF_LONG_LONG__" (sz .llong)]
  if !p.rejects .int128 then ms := ms.push (obj "__SIZEOF_INT128__" (sz .int128))
  ms := ms ++ #[obj "__SIZEOF_POINTER__" (toString t.pointer.size),
    obj "__SIZEOF_FLOAT__" (toString (t.floatLayout .float).size),
    obj "__SIZEOF_DOUBLE__" (toString (t.floatLayout .double).size),
    obj "__SIZEOF_LONG_DOUBLE__" (toString (t.floatLayout .longDouble).size),
    obj "__SIZEOF_SIZE_T__" (sz t.sizeT), obj "__SIZEOF_PTRDIFF_T__" (sz t.ptrdiffT),
    obj "__SIZEOF_WCHAR_T__" (sz t.wcharT), obj "__SIZEOF_WINT_T__" (sz t.wintT)]
  -- Limits and widths of the standard types.
  let maxOf (k : IntKind) : String :=
    -- Types narrower than `int` have `int` constants.
    natToHex (t.intMax k) ++ k.constSuffix
  let width (k : IntKind) := toString (t.intWidth k)
  ms := ms ++ #[obj "__SCHAR_MAX__" (maxOf .schar), obj "__SHRT_MAX__" (maxOf .short),
    obj "__INT_MAX__" (maxOf .int), obj "__LONG_MAX__" (maxOf .long),
    obj "__LONG_LONG_MAX__" (maxOf .llong),
    obj "__WCHAR_MAX__" (maxOf t.wcharT),
    obj "__WCHAR_MIN__" (if t.isSigned t.wcharT then "(-__WCHAR_MAX__ - 1)"
      else "0" ++ t.wcharT.constSuffix),
    obj "__WINT_MAX__" (maxOf t.wintT),
    obj "__WINT_MIN__" (if t.isSigned t.wintT then "(-__WINT_MAX__ - 1)"
      else "0" ++ t.wintT.constSuffix),
    obj "__PTRDIFF_MAX__" (maxOf t.ptrdiffT), obj "__SIZE_MAX__" (maxOf t.sizeT),
    obj "__SCHAR_WIDTH__" (width .schar), obj "__SHRT_WIDTH__" (width .short),
    obj "__INT_WIDTH__" (width .int), obj "__LONG_WIDTH__" (width .long),
    obj "__LONG_LONG_WIDTH__" (width .llong),
    -- Clang's `<limits.h>` uses these two for `LLONG_WIDTH`, `ULLONG_WIDTH`
    -- and `BOOL_WIDTH` (C23 5.2.5.3.2).
    obj "__LLONG_WIDTH__" (width .llong), obj "__BOOL_WIDTH__" (width .bool),
    obj "__PTRDIFF_WIDTH__" (width t.ptrdiffT),
    obj "__SIZE_WIDTH__" (width t.sizeT), obj "__WCHAR_WIDTH__" (width t.wcharT),
    obj "__WINT_WIDTH__" (width t.wintT),
    obj "__INTMAX_MAX__" (maxOf t.intmaxT), obj "__UINTMAX_MAX__" (maxOf t.uintmaxT),
    obj "__INTMAX_WIDTH__" (width t.intmaxT),
    obj "__INTPTR_MAX__" (maxOf t.intptrT), obj "__UINTPTR_MAX__" (maxOf t.uintptrT),
    obj "__INTPTR_WIDTH__" (width t.intptrT),
    obj "__SIG_ATOMIC_MAX__" (maxOf t.sigAtomicT),
    obj "__SIG_ATOMIC_MIN__" "(-__SIG_ATOMIC_MAX__ - 1)",
    obj "__SIG_ATOMIC_WIDTH__" (width t.sigAtomicT)]
  -- The typedef macros used by the compiler's `<stddef.h>` and `<stdint.h>`.
  let ty (k : IntKind) := k.macroSpelling
  ms := ms ++ #[obj "__SIZE_TYPE__" (ty t.sizeT), obj "__PTRDIFF_TYPE__" (ty t.ptrdiffT),
    obj "__WCHAR_TYPE__" (ty t.wcharT), obj "__WINT_TYPE__" (ty t.wintT),
    obj "__INTMAX_TYPE__" (ty t.intmaxT), obj "__UINTMAX_TYPE__" (ty t.uintmaxT),
    obj "__CHAR16_TYPE__" (ty t.char16T), obj "__CHAR32_TYPE__" (ty t.char32T),
    obj "__SIG_ATOMIC_TYPE__" (ty t.sigAtomicT),
    obj "__INTPTR_TYPE__" (ty t.intptrT), obj "__UINTPTR_TYPE__" (ty t.uintptrT)]
  -- C23 7.30: `char8_t` (glibc's `<uchar.h>` takes it from `__CHAR8_TYPE__`)
  -- is `unsigned char`.
  if d.std == .c23 then ms := ms.push (obj "__CHAR8_TYPE__" (ty .uchar))
  -- `<stdint.h>` exact-width, least-width and fast types, and their
  -- constant macros (C11 7.20.4).
  -- The suffix that `INTn_C(c)` pastes on: that of the promoted type.
  let cSuffix (k : IntKind) : String :=
    if k.rank < IntKind.int.rank then "" else k.constSuffix
  let cMacro (n : String) (k : IntKind) : MacroDef :=
    let s := cSuffix k
    { name := n, params := some ["c"], body := if s.isEmpty then "c" else "c ## " ++ s }
  for n in [8, 16, 32, 64] do
    let s := toString n
    ms := ms ++ #[obj s!"__INT{s}_TYPE__" (ty (t.intN n)),
      obj s!"__UINT{s}_TYPE__" (ty (t.uintN n)),
      obj s!"__INT{s}_MAX__" (maxOf (t.intN n)),
      obj s!"__UINT{s}_MAX__" (maxOf (t.uintN n)),
      cMacro s!"__INT{s}_C" (t.intN n), cMacro s!"__UINT{s}_C" (t.uintN n),
      obj s!"__INT_LEAST{s}_TYPE__" (ty (t.intN n)),
      obj s!"__UINT_LEAST{s}_TYPE__" (ty (t.uintN n)),
      obj s!"__INT_LEAST{s}_MAX__" (maxOf (t.intN n)),
      obj s!"__UINT_LEAST{s}_MAX__" (maxOf (t.uintN n)),
      obj s!"__INT_LEAST{s}_WIDTH__" (width (t.intN n)),
      obj s!"__INT_FAST{s}_TYPE__" (ty (t.intFastN n)),
      obj s!"__UINT_FAST{s}_TYPE__" (ty (t.uintFastN n)),
      obj s!"__INT_FAST{s}_MAX__" (maxOf (t.intFastN n)),
      obj s!"__UINT_FAST{s}_MAX__" (maxOf (t.uintFastN n)),
      obj s!"__INT_FAST{s}_WIDTH__" (width (t.intFastN n))]
  ms := ms ++ #[cMacro "__INTMAX_C" t.intmaxT, cMacro "__UINTMAX_C" t.uintmaxT]
  -- `<float.h>` (C11 5.2.4.2.2). Constants are written with the suffix of
  -- their own type, so no conversion between floating types is needed.
  ms := ms ++ #[obj "__FLT_RADIX__" "2", obj "__FLT_EVAL_METHOD__" "0",
    obj "__FLT_EVAL_METHOD_TS_18661_3__" "0"]
  for (k, pre, suf) in [(FloatKind.float, "FLT", "F"), (.double, "DBL", ""),
      (.longDouble, "LDBL", "L")] do
    let p := (t.floatFormat k).macroParams
    ms := ms ++ #[obj s!"__{pre}_MANT_DIG__" (toString p.mantDig),
      obj s!"__{pre}_DIG__" (toString p.dig),
      obj s!"__{pre}_MIN_EXP__" (intMacro p.minExp),
      obj s!"__{pre}_MIN_10_EXP__" (intMacro p.min10Exp),
      obj s!"__{pre}_MAX_EXP__" (intMacro p.maxExp),
      obj s!"__{pre}_MAX_10_EXP__" (intMacro p.max10Exp),
      obj s!"__{pre}_DECIMAL_DIG__" (toString p.decimalDig),
      obj s!"__{pre}_MAX__" (p.max ++ suf), obj s!"__{pre}_NORM_MAX__" (p.max ++ suf),
      obj s!"__{pre}_MIN__" (p.min ++ suf), obj s!"__{pre}_EPSILON__" (p.epsilon ++ suf),
      obj s!"__{pre}_DENORM_MIN__" (p.denormMin ++ suf),
      obj s!"__{pre}_HAS_DENORM__" "1", obj s!"__{pre}_HAS_INFINITY__" "1",
      obj s!"__{pre}_HAS_QUIET_NAN__" "1", obj s!"__{pre}_IS_IEC_60559__" "1"]
  ms := ms.push (obj "__DECIMAL_DIG__"
    (toString (t.floatFormat .longDouble).macroParams.decimalDig))
  -- Memory orders, used by `<stdatomic.h>` and the `__atomic_*` builtins.
  ms := ms ++ #[obj "__ATOMIC_RELAXED" "0", obj "__ATOMIC_CONSUME" "1",
    obj "__ATOMIC_ACQUIRE" "2", obj "__ATOMIC_RELEASE" "3", obj "__ATOMIC_ACQ_REL" "4",
    obj "__ATOMIC_SEQ_CST" "5"]
  -- GCC's advertisements of its atomic builtins and lock-free atomic
  -- types: not with a profile that rejects them, as without the feature.
  if f.atomics && !p.rejects .atomics then
    let lf (k : IntKind) := if t.isLockFree (t.intLayout k).size then "2" else "1"
    ms := ms ++ #[obj "__GCC_ATOMIC_BOOL_LOCK_FREE" (lf .bool),
      obj "__GCC_ATOMIC_CHAR_LOCK_FREE" (lf .char),
      obj "__GCC_ATOMIC_CHAR16_T_LOCK_FREE" (lf t.char16T),
      obj "__GCC_ATOMIC_CHAR32_T_LOCK_FREE" (lf t.char32T),
      obj "__GCC_ATOMIC_WCHAR_T_LOCK_FREE" (lf t.wcharT),
      obj "__GCC_ATOMIC_SHORT_LOCK_FREE" (lf .short),
      obj "__GCC_ATOMIC_INT_LOCK_FREE" (lf .int),
      obj "__GCC_ATOMIC_LONG_LOCK_FREE" (lf .long),
      obj "__GCC_ATOMIC_LLONG_LOCK_FREE" (lf .llong),
      obj "__GCC_ATOMIC_POINTER_LOCK_FREE"
        (if t.isLockFree t.pointer.size then "2" else "1"),
      obj "__GCC_ATOMIC_TEST_AND_SET_TRUEVAL" "1"]
    for n in t.syncCasSizes do
      ms := ms.push (obj s!"__GCC_HAVE_SYNC_COMPARE_AND_SWAP_{n}" "1")
  return ms.toList

end LeanCFrontend
