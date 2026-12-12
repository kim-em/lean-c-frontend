#!/usr/bin/env bash
# The classification and comparison macros of <math.h> (C11 7.12.3 and
# 7.12.14) through the frontend's own <math.h> (LeanCFrontend/Preprocess/
# Headers.lean), with the host compiler CC (default cc) and Clang when one
# is installed, in every dialect:
#  - the expansion of every macro, applied to float, double and int
#    arguments, contains no reserved name other than _Generic, the builtins
#    that the frontend accepts (docs/PREPROCESSING.md, Builtins in header
#    macros), the frontend's own __lean_cfront_ functions, and glibc's long
#    double functions __fpclassifyl, __finitel, __isinfl, __isnanl and
#    __signbitl, which may be named (as an association of a generic
#    selection) but never called: a call would convert the argument to
#    long double, a value that the frontend rejects;
#  - the macros give the same results as the host compiler's own (glibc's
#    macros on its builtins) for NaNs, infinities, zeros, subnormal, normal
#    and largest values of float and double, and pairs of them, and
#    evaluate their arguments once. The host compiler compiles the test
#    with the frontend's header directory searched first (as
#    tests/headers/tgmath.sh does: glibc's declarations for the frontend
#    use typedefs such as _Float32 that are keywords in the host compiler).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

CCS="${CC:-cc}"
for c in clang clang-22 clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang-15 clang-14; do
  if command -v "$c" > /dev/null 2>&1; then CCS="$CCS $c"; break; fi
done

CLASS="fpclassify isfinite isinf isnan isnormal signbit"
CMP="isgreater isgreaterequal isless islessequal islessgreater isunordered"

# The expansion check: every macro on float, double and int arguments.
{
  printf '#include <math.h>\nfloat f; double d; int i;\nvoid lcf_begin(void) {\n'
  for m in $CLASS; do for a in f d i; do printf '  (void)%s(%s);\n' "$m" "$a"; done; done
  for m in $CMP; do for a in f d i; do for b in f d i; do
    printf '  (void)%s(%s, %s);\n' "$m" "$a" "$b"; done; done; done
  printf '}\n'
} > "$WORK/x.c"

# The semantic check. NaN and -NaN come from 0.0/0.0 at run time.
cat > "$WORK/s.c" <<'EOF'
#include <math.h>
#include <float.h>
extern int printf(const char *, ...);
static volatile double vzero = 0.0;
int main(void) {
  double dv[11]; float fv[11];
  dv[0] = vzero / vzero; dv[1] = -dv[0]; dv[2] = HUGE_VAL; dv[3] = -HUGE_VAL; dv[4] = 0.0;
  dv[5] = -0.0; dv[6] = DBL_TRUE_MIN; dv[7] = -DBL_MIN; dv[8] = 1.5; dv[9] = -DBL_MAX;
  dv[10] = DBL_MIN / 2;
  for (int k = 0; k < 11; k++) fv[k] = (float)dv[k];
  fv[6] = FLT_TRUE_MIN; fv[7] = -FLT_MIN; fv[9] = -FLT_MAX; fv[10] = FLT_MIN / 2;
  int n = 0;
  for (int k = 0; k < 11; k++) {
    int i = k;
#define C1(m, v) do { int j = 0; int r = !!m(v[i + 0 * j++]); \
        printf("%s %s %d %d %d\n", #m, #v, k, r, j); } while (0)
    printf("fpclassify f %d %d\n", k, fpclassify(fv[k]));
    printf("fpclassify d %d %d\n", k, fpclassify(dv[k]));
    C1(isfinite, fv); C1(isfinite, dv); C1(isinf, fv); C1(isinf, dv); C1(isnan, fv);
    C1(isnan, dv); C1(isnormal, fv); C1(isnormal, dv); C1(signbit, fv); C1(signbit, dv);
    for (int l = 0; l < 11; l++) {
#define C2(m, a, b) do { int j = 0, j2 = 0; int r = !!m(a[k + 0 * j++], b[l + 0 * j2++]); \
        printf("%s %d %d %d %d\n", #m, k, l, r, j + j2); n++; } while (0)
      C2(isgreater, dv, fv); C2(isgreaterequal, fv, dv); C2(isless, dv, dv);
      C2(islessequal, fv, fv); C2(islessgreater, dv, fv); C2(isunordered, fv, dv);
    }
  }
  return n == 0;
}
EOF

dir=$("$BIN" --print-cpp-env | sed -n 's/^frontend-include-dir: //p')
if [ -z "$dir" ] || [ ! -f "$dir/math.h" ]; then
  echo "FAIL: no frontend-include-dir with math.h in --print-cpp-env"; exit 1
fi
# The builtins that the frontend accepts (as in tests/headers/limits.sh).
for b in va_list va_start va_arg va_end va_copy offsetof expect unreachable trap constant_p \
    bswap16 bswap32 bswap64 clz clzl clzll ctz ctzl ctzll popcount popcountl popcountll \
    fabs sqrt memcpy add_overflow sub_overflow mul_overflow \
    inf inff huge_val huge_valf nan nanf; do
  echo "__builtin_$b"
done > "$WORK/allowed.txt"
printf '%s\n' _Generic __fpclassifyl __finitel __isinfl __isnanl __signbitl >> "$WORK/allowed.txt"

fail=0
for cc in $CCS; do
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    tag="$cc $std"
    hoststd=$std
    case $std in
      *23) "$cc" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
    esac
    if ! "$BIN" --cc="$cc" -std=$std -E "$WORK/x.c" > "$WORK/x.i" 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ]; then
      echo "FAIL [$tag] preprocessing the macro uses:"; head -5 "$WORK/err.txt"; fail=1; continue
    fi
    body=$(awk '/^# [0-9]+ "/ { here = (index($0, "x.c\"") > 0); next } here' "$WORK/x.i" |
      tr '\n' ' ' | sed 's/.*lcf_begin//')
    left=$(printf '%s\n' "$body" | grep -oE '\b_[A-Za-z_][A-Za-z0-9_]*' | grep -v '^__lean_cfront_' |
      grep -vxF -f "$WORK/allowed.txt" | sort -u | tr '\n' ' ' || true)
    calls=$(printf '%s\n' "$body" | grep -oE '\b__(fpclassify|finite|isinf|isnan|signbit)l *\(' |
      sort -u | tr '\n' ' ' || true)
    if [ -n "$left" ]; then
      echo "FAIL [$tag] the macros expand to names outside the accepted set: $left"; fail=1
    elif [ -n "$calls" ]; then
      echo "FAIL [$tag] the macros call long double functions: $calls"; fail=1
    elif ! env -u CPATH -u C_INCLUDE_PATH "$cc" -std=$hoststd -w "$WORK/s.c" -o "$WORK/native" \
        2> "$WORK/err.txt" ||
        ! env -u CPATH -u C_INCLUDE_PATH "$cc" -std=$hoststd -w -isystem "$dir" "$WORK/s.c" \
          -o "$WORK/front" 2> "$WORK/err.txt"; then
      echo "FAIL [$tag] the semantic test does not compile:"; head -5 "$WORK/err.txt"; fail=1
    elif ! "$WORK/native" > "$WORK/native.txt" || ! "$WORK/front" > "$WORK/front.txt"; then
      echo "FAIL [$tag] the semantic test does not run"; fail=1
    elif ! cmp -s "$WORK/native.txt" "$WORK/front.txt"; then
      echo "FAIL [$tag] the frontend's macros differ from the host's:"
      diff "$WORK/native.txt" "$WORK/front.txt" | head -10; fail=1
    elif grep -qv ' 1$' <(grep -v '^fpclassify' "$WORK/front.txt" | awk '$1 ~ /^is(greater|less|unordered)/ { print ($NF == 2 ? "x 1" : "x 0"); next } { print ($NF == 1 ? "x 1" : "x 0") }'); then
      echo "FAIL [$tag] an argument is not evaluated exactly once"; fail=1
    else
      echo "ok [$tag] $(grep -c . "$WORK/front.txt") classification and comparison results agree"
    fi
  done
done
exit $fail
