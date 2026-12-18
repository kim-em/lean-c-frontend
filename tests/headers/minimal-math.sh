#!/usr/bin/env bash
# The minimal variant of the frontend's <math.h> (#296; --minimal-math,
# docs/PREPROCESSING.md, The frontend's headers), with both preprocessors
# (the external one with the host compiler CC, default cc):
#  - the toolchain's lean.h, with -DNDEBUG, under lean-ffi-proofs' profile
#    (gnu17, --reject=bit-field-type, the elementwise builtins off) and the
#    option, elaborates without an error; its preprocessed text has no FENV
#    pragma, no __builtin_inf* and no frontend function but those of isnan
#    and signbit, its AST (--emit=json) no FENV pragma, and its typed tree
#    (--emit=typed-json) no __builtin_inf*; without the option the text has
#    both (the checks see them);
#  - the option predefines __LEAN_C_FRONTEND_MINIMAL_MATH__;
#  - the other macros are glibc's: isinf, isfinite, fpclassify and isnormal
#    call glibc's functions (which the interpreter reports as unsupported
#    external calls), and the comparison macros are GCC builtins that the
#    frontend rejects (unsupported.builtin);
#  - the option's headers are in their own directory, the sibling of the
#    full headers' one, which keeps its name and its math.h;
#  - the host compiler, and Clang when one is installed, compiling a test
#    with the option's header directory searched first (as the external
#    preprocessor's command has it), give the same isnan and signbit
#    results as with glibc's own
#    macros (GCC's builtins), on float, double and long double NaNs (quiet,
#    signalling, both signs, payloads), infinities, zeros, denormals and
#    numbers.
# The lean.h checks need `lean` (the repository's toolchain); without it
# they are a skip, recorded in $CFRONTEND_SKIP_LOG.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
CC="${CC:-cc}"
fail=0
bad() { echo "FAIL $*"; fail=1; }

PROFILE=(-std=gnu17 -DNDEBUG --reject=bit-field-type)
LEANP=""
if command -v lean > /dev/null; then LEANP=$(cd "$ROOT" && lean --print-prefix 2> /dev/null) || LEANP=""; fi
if [ -z "$LEANP" ] || [ ! -f "$LEANP/include/lean/lean.h" ]; then
  if [ "${CI:-}" = true ]; then echo "FAIL: lean is not installed"; exit 1; fi
  echo "skipped: the lean.h checks (lean is not installed)"
  [ -n "${CFRONTEND_SKIP_LOG:-}" ] && echo "lean is not installed (minimal math.h)" >> "$CFRONTEND_SKIP_LOG"
else
  printf '#include <lean/lean.h>\n' > "$WORK/l.c"
  for cpp in internal "external --cc=$CC"; do
    tag="lean.h, --cpp=${cpp%% *}"
    # shellcheck disable=SC2086
    fe=("$BIN" --cpp=$cpp "${PROFILE[@]}" -I "$LEANP/include")
    if ! "${fe[@]}" --minimal-math -w "$WORK/l.c" > /dev/null 2> "$WORK/err"; then
      bad "[$tag] does not elaborate with --minimal-math:"; head -5 "$WORK/err"; continue
    fi
    "${fe[@]}" --minimal-math -w -E "$WORK/l.c" > "$WORK/on.i"
    "${fe[@]}" -w -E "$WORK/l.c" > "$WORK/off.i"
    "${fe[@]}" --minimal-math -w --emit=json "$WORK/l.c" > "$WORK/on.json"
    "${fe[@]}" --minimal-math -w --emit=typed-json "$WORK/l.c" > "$WORK/on.typed.json"
    names=$(grep -o '__lean_cfront_[A-Za-z0-9_]*' "$WORK/on.i" | grep -v '^__lean_cfront_features' | LC_ALL=C sort -u | tr '\n' ' ')
    if grep -q 'FENV' "$WORK/on.i" || grep -q '__builtin_inf' "$WORK/on.i"; then
      bad "[$tag] the preprocessed text has a FENV pragma or __builtin_inf"
    elif [ "$names" != "__lean_cfront_isnan __lean_cfront_isnanf __lean_cfront_isnanl __lean_cfront_signbit __lean_cfront_signbitf __lean_cfront_signbitl " ]; then
      bad "[$tag] the frontend's functions in the text: $names"
    elif grep -q 'FENV' "$WORK/on.json"; then
      bad "[$tag] the AST has a FENV pragma"
    elif grep -q '__builtin_inf' "$WORK/on.typed.json"; then
      bad "[$tag] the typed tree has a __builtin_inf call"
    elif ! grep -q 'FENV_ACCESS' "$WORK/off.i" || ! grep -q '__builtin_inf' "$WORK/off.i"; then
      bad "[$tag] without the option the text has no FENV pragma or no __builtin_inf: the checks see nothing"
    else
      echo "ok [$tag] elaborates with the minimal math.h: no FENV pragma, no __builtin_inf"
    fi
  done
fi

# The macro, and glibc's other macros.
printf '#ifdef __LEAN_C_FRONTEND_MINIMAL_MATH__\nint on = __LEAN_C_FRONTEND_MINIMAL_MATH__;\n#else\nint off;\n#endif\n' > "$WORK/m.c"
cat > "$WORK/g.c" <<'EOF'
#include <math.h>
volatile double d = 1.0; volatile float f = 2.0f; volatile long double l = 3.0L;
int main(void) { return isinf(d) + isfinite(f) + fpclassify(l) + isnormal(d); }
EOF
printf '#include <math.h>\nint c(double d, float f) { return isgreater(d, f); }\n' > "$WORK/c.c"
for cpp in internal "external --cc=$CC"; do
  tag="--cpp=${cpp%% *}"
  # shellcheck disable=SC2086
  fe=("$BIN" --cpp=$cpp -w)
  # The text without line markers and white space.
  squash() { grep -v '^#' | tr -d ' \t\n'; }
  if [ "$("${fe[@]}" --minimal-math -E "$WORK/m.c" | squash)" = 'inton=1;' ] &&
     [ "$("${fe[@]}" -E "$WORK/m.c" | squash)" = 'intoff;' ]; then :
  else bad "[$tag] the option does not predefine __LEAN_C_FRONTEND_MINIMAL_MATH__ (as 1), or not only with it"; fi
  calls=$("${fe[@]}" --minimal-math -E "$WORK/g.c" | grep -oE '\b__(isinf|finitef|fpclassifyl|fpclassify)\b' | LC_ALL=C sort -u | tr '\n' ' ')
  if [ "$calls" != "__finitef __fpclassify __fpclassifyl __isinf " ]; then
    bad "[$tag] glibc's classification macros do not call its functions: $calls"
  elif { "${fe[@]}" --minimal-math --run "$WORK/g.c" > "$WORK/run.out" || true; } &&
       ! grep -q '^observation 1: unsupported external-call' "$WORK/run.out"; then
    bad "[$tag] glibc's classification functions in the interpreter: not an unsupported external call"
  elif "${fe[@]}" --minimal-math "$WORK/c.c" > /dev/null 2> "$WORK/err" ||
       ! grep -q "__builtin_isgreater.*\[unsupported.builtin\]" "$WORK/err"; then
    bad "[$tag] glibc's isgreater is not refused (unsupported.builtin)"; head -3 "$WORK/err"
  else
    echo "ok [$tag] the macro is predefined; glibc's other macros call its functions or are refused"
  fi
done

# The results, with the host compiler and Clang compiling the header.
cat > "$WORK/s.c" <<'EOF'
#include <math.h>
#include <float.h>
extern int printf(const char *, ...);
static volatile double vz = 0.0;
static float fb(unsigned u) { union { unsigned u; float f; } v = { u }; return v.f; }
static double db(unsigned long long u) { union { unsigned long long u; double d; } v = { u }; return v.d; }
int main(void) {
  static const unsigned fs[] = { 0, 0x80000000u, 1, 0x807fffffu, 0x00800000u, 0x7f7fffffu,
    0x7f800000u, 0xff800000u, 0x7fc00000u, 0xffc00000u, 0x7f800001u, 0xff800001u, 0x7fbfffffu,
    0xffffffffu };
  static const unsigned long long ds[] = { 0, 0x8000000000000000ull, 1, 0x800fffffffffffffull,
    0x7fefffffffffffffull, 0x7ff0000000000000ull, 0xfff0000000000000ull, 0x7ff8000000000000ull,
    0xfff8000000000000ull, 0x7ff0000000000001ull, 0xfff0000000000001ull, 0x7ff7ffffffffffffull,
    0xffffffffffffffffull };
  for (unsigned i = 0; i < sizeof fs / sizeof fs[0]; i++) {
    volatile float x = fb(fs[i]);
    printf("f %u %d %d\n", i, isnan(x) != 0, signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof ds / sizeof ds[0]; i++) {
    volatile double x = db(ds[i]);
    volatile long double l = x;
    printf("d %u %d %d %d %d\n", i, isnan(x) != 0, signbit(x) != 0, isnan(l) != 0, signbit(l) != 0);
  }
  volatile long double lv[] = { LDBL_TRUE_MIN, -LDBL_MAX, LDBL_MIN, -0.0L, (long double)vz / vz,
    -((long double)vz / vz) };
  for (unsigned i = 0; i < sizeof lv / sizeof lv[0]; i++)
    printf("l %u %d %d\n", i, isnan(lv[i]) != 0, signbit(lv[i]) != 0);
  return 0;
}
EOF
full=$(env -u CPATH -u C_INCLUDE_PATH "$BIN" --cc="$CC" --print-cpp-env | sed -n 's/^frontend-include-dir: //p')
# The first -isystem directory of the command, which the external
# preprocessor runs (no CPATH or C_INCLUDE_PATH directories come first).
dir=$(env -u CPATH -u C_INCLUDE_PATH "$BIN" --cc="$CC" --minimal-math --print-cpp-command x.c |
  grep -o -- '-isystem [^ ]*' | head -1 | cut -d' ' -f2)
fulldir=$(env -u CPATH -u C_INCLUDE_PATH "$BIN" --cc="$CC" --print-cpp-command x.c |
  grep -o -- '-isystem [^ ]*' | head -1 | cut -d' ' -f2)
if [ -z "$full" ] || [ ! -f "$full/math.h" ] || [ -z "$dir" ] || [ ! -f "$dir/math.h" ]; then
  bad "no frontend-include-dir with math.h in --print-cpp-env, or none in --minimal-math --print-cpp-command"
elif [ "$fulldir" != "$full" ] || [ "$dir" = "$full" ] || [ "$(dirname "$dir")" != "$(dirname "$full")" ]; then
  bad "the option's header directory $dir is not the sibling of the full headers' $full (without the option: $fulldir)"
elif ! grep -q 'FENV_ACCESS' "$full/math.h" || grep -q 'FENV' "$dir/math.h" ||
     ! grep -q '__lean_cfront_signbitl' "$dir/math.h"; then
  bad "the math.h of $dir is not the minimal one, or that of $full not the full one"
else
  echo "ok the option's headers are in their own directory, $(basename "$dir")"
  CCS="$CC"
  for c in clang clang-22 clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang-15 clang-14; do
    if command -v "$c" > /dev/null 2>&1; then CCS="$CCS $c"; break; fi
  done
  for cc in $CCS; do
    if ! env -u CPATH -u C_INCLUDE_PATH "$cc" -std=gnu17 -w "$WORK/s.c" -o "$WORK/native" 2> "$WORK/err" ||
       ! env -u CPATH -u C_INCLUDE_PATH "$cc" -std=gnu17 -w -isystem "$dir" \
         "$WORK/s.c" -o "$WORK/front" 2> "$WORK/err"; then
      bad "[$cc] the results test does not compile:"; head -5 "$WORK/err"
    elif ! "$WORK/native" > "$WORK/native.txt" || ! "$WORK/front" > "$WORK/front.txt"; then
      bad "[$cc] the results test does not run"
    elif ! cmp -s "$WORK/native.txt" "$WORK/front.txt"; then
      bad "[$cc] the minimal isnan and signbit differ from the host's:"
      diff "$WORK/native.txt" "$WORK/front.txt" | head -10 || true
    else
      echo "ok [$cc] $(grep -c . "$WORK/front.txt") lines of isnan and signbit results agree"
    fi
  done
fi
exit $fail
