#!/usr/bin/env bash
# The values of the standard macros of <limits.h>, <stdint.h>, <float.h>
# and <stdbool.h> (C11 5.2.4.2, 7.18, 7.20; C23 5.2.5.3, 7.22), through the
# frontend, against the host compiler's own values (PLAN.md, Preprocessing:
# the headers must take paths this frontend supports, with the target's
# values).
#
# For every host compiler (CC, default cc, and Clang when one is
# installed) and every dialect, with and without the C23 width macros
# requested through __STDC_WANT_IEC_60559_BFP_EXT__ (C11 TS 18661-1), a
# probe program shows each macro that is defined, as its name, the type of
# its expansion (by a generic selection) and its value (as a long double,
# which holds every value of these macros exactly):
#  - natively: the host compiler compiles the probe with its own headers
#    and predefined macros;
#  - through the frontend: `lean-cfront -E` preprocesses the probe, and the
#    host compiler compiles the expansions alone (no headers), which must
#    not contain any reserved identifier (a macro the frontend left
#    undefined, which the host compiler would expand itself), except
#    _Generic, _Bool and the builtins that the frontend accepts (below; the
#    host compiler would accept any of its own builtins).
# The two outputs must be equal, except for the deliberate differences
# below. A macro that the frontend leaves expanding to an undefined name
# (as Clang's <limits.h> did with __LLONG_WIDTH__) is reported; one that it
# leaves undefined is missing from the output. A mutation
# self-check makes sure that a wrong value and a missing macro are reported.
# The feature queries (__has_builtin, __has_extension, __has_feature) are
# checked too (below).
#
# CFRONTEND_TARGET selects another target than x86-64 Linux (aarch64-linux,
# x86_64-linux-ldbl64), with CC a compiler for it (Clang is then not tried)
# and CFRONTEND_RUN the command that runs its programs, for example
#   CFRONTEND_TARGET=aarch64-linux CC=aarch64-linux-gnu-gcc \
#     CFRONTEND_RUN="qemu-aarch64 -L /usr/aarch64-linux-gnu" tests/headers/limits.sh
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

CCS="${CC:-cc}"
TARGET="${CFRONTEND_TARGET:-x86_64-linux}"
read -r -a RUN <<< "${CFRONTEND_RUN:-}"
if [ "$TARGET" = x86_64-linux ]; then
  for c in clang clang-22 clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang-15 clang-14; do
    if command -v "$c" > /dev/null 2>&1; then CCS="$CCS $c"; break; fi
  done
fi

# The macros, as expressions. Function-like ones are applied to 1.
MACROS="CHAR_BIT SCHAR_MIN SCHAR_MAX UCHAR_MAX CHAR_MIN CHAR_MAX MB_LEN_MAX SHRT_MIN SHRT_MAX
USHRT_MAX INT_MIN INT_MAX UINT_MAX LONG_MIN LONG_MAX ULONG_MAX LLONG_MIN LLONG_MAX ULLONG_MAX
BOOL_MAX BOOL_WIDTH CHAR_WIDTH SCHAR_WIDTH UCHAR_WIDTH SHRT_WIDTH USHRT_WIDTH INT_WIDTH
UINT_WIDTH LONG_WIDTH ULONG_WIDTH LLONG_WIDTH ULLONG_WIDTH BITINT_MAXWIDTH
INTPTR_MIN INTPTR_MAX UINTPTR_MAX INTPTR_WIDTH UINTPTR_WIDTH INTMAX_MIN INTMAX_MAX UINTMAX_MAX
INTMAX_WIDTH UINTMAX_WIDTH PTRDIFF_MIN PTRDIFF_MAX PTRDIFF_WIDTH SIG_ATOMIC_MIN SIG_ATOMIC_MAX
SIG_ATOMIC_WIDTH SIZE_MAX SIZE_WIDTH WCHAR_MIN WCHAR_MAX WCHAR_WIDTH WINT_MIN WINT_MAX
WINT_WIDTH INTMAX_C(1) UINTMAX_C(1)
FLT_RADIX FLT_EVAL_METHOD FLT_ROUNDS DECIMAL_DIG INFINITY
true false __bool_true_false_are_defined"
for n in 8 16 32 64; do
  for p in INT INT_LEAST INT_FAST; do
    MACROS="$MACROS ${p}${n}_MIN ${p}${n}_MAX U${p}${n}_MAX ${p}${n}_WIDTH U${p}${n}_WIDTH"
  done
  MACROS="$MACROS INT${n}_C(1) UINT${n}_C(1)"
done
for f in FLT DBL LDBL; do
  for s in MANT_DIG DIG DECIMAL_DIG MIN_EXP MIN_10_EXP MAX_EXP MAX_10_EXP MAX EPSILON MIN \
      TRUE_MIN HAS_SUBNORM NORM_MAX IS_IEC_60559; do
    MACROS="$MACROS ${f}_$s"
  done
done

# The deliberate differences, as `CC-FAMILY NAME NATIVE FRONTEND` lines of
# the outputs (FRONTEND `-` for a macro the frontend does not define):
#  - BITINT_MAXWIDTH: _BitInt is not in the frontend's C23 subset
#    (PLAN.md, Accepted language), so it does not define
#    __BITINT_MAXWIDTH__, and BITINT_MAXWIDTH must be absent through the
#    frontend (FRONTEND `-`). GCC's <limits.h> then does not define it;
#    Clang's defines it as __BITINT_MAXWIDTH__ in C23 regardless, and the
#    frontend's own <limits.h> removes that dangling definition (a
#    definition left behind fails the undefined-name check below);
#  - BOOL_WIDTH with Clang 15: its __BOOL_WIDTH__ is 8, but the width of
#    bool is 1 (C23 5.2.5.3.2: BOOL_WIDTH is 1), which is the frontend's;
#  - FLT_IS_IEC_60559, DBL_IS_IEC_60559 and LDBL_IS_IEC_60559 with GCC 11
#    and 12: 2 there, with a different meaning, and 1 here (C23 5.2.5.3.3;
#    see tests/cli/predefined.sh), written 0x8p-2 and 0x8p-3 by %La, and
#    0x1p+1 and 0x1p+0 by %a for x86_64-linux-ldbl64 (below).
allowed() {  # allowed FAMILY NATIVE-LINE FRONTEND-LINE
  case "$1|$2|$3" in
    *"|BITINT_MAXWIDTH "*"|-") return 0;;
    "clang|BOOL_WIDTH int 0x8p+0|BOOL_WIDTH int 0x8p-3") return 0;;
    "gcc|"*"_IS_IEC_60559 int 0x8p-2|"*"_IS_IEC_60559 int 0x8p-3") return 0;;
    "gcc|"*"_IS_IEC_60559 int 0x1p+1|"*"_IS_IEC_60559 int 0x1p+0") return 0;;
  esac
  return 1
}

cat > "$WORK/prelude.h" <<'PRE'
#define lcf_type(x) _Generic((x), _Bool: "_Bool", char: "char", signed char: "signed char", \
  unsigned char: "unsigned char", short: "short", unsigned short: "unsigned short", \
  int: "int", unsigned: "unsigned", long: "long", unsigned long: "unsigned long", \
  long long: "long long", unsigned long long: "unsigned long long", float: "float", \
  double: "double", long double: "long double", default: "other")
#define lcf_show(n, x) __builtin_printf("%s %s %La\n", n, lcf_type(x), (long double)(x))
#define lcf_begin
#define lcf_end
PRE
# With a binary64 long double (x86_64-linux-ldbl64, CC then a compiler
# that runs with -mlong-double-64), glibc's %La would read an x87 value:
# the values are shown as doubles, which is what such a long double holds.
case $TARGET in
  *-ldbl64) sed -i 's/%La\\n", n, lcf_type(x), (long double)(x)/%a\\n", n, lcf_type(x), (double)(x)/' "$WORK/prelude.h";;
esac

# probe BFP: the probe program.
probe() {
  [ "$1" = 1 ] && printf '#define __STDC_WANT_IEC_60559_BFP_EXT__ 1\n'
  printf '#include <limits.h>\n#include <stdint.h>\n#include <float.h>\n#include <stdbool.h>\n'
  printf 'lcf_begin int main(void) {\n'
  for m in $MACROS; do
    printf '#ifdef %s\nlcf_show("%s", (%s));\n#endif\n' "${m%%(*}" "${m%%(*}" "$m"
  done
  printf 'return 0; } lcf_end\n'
}

# frontend_program FILE.i: the prelude and the probe's expansions.
frontend_program() {
  cat "$WORK/prelude.h"
  grep -v '^# [0-9]' "$1" | tr '\n' ' ' |
    sed -e 's/.*lcf_begin//' -e 's/lcf_end.*//' -e 's/;/;\n/g'
  echo
}

# compare FAMILY NATIVE.txt FRONTEND.txt: print each difference that is not
# allowed; status 1 if there is one.
compare() {
  awk '{ print $1 }' "$2" "$3" | sort -u | while read -r name; do
    a=$(grep -m1 "^$name " "$2" || true); b=$(grep -m1 "^$name " "$3" || echo -)
    [ -z "$a" ] && a=-
    if [ "$a" != "$b" ] && ! allowed "$1" "$a" "$b"; then
      echo "  native '$a', frontend '$b'"
    fi
  done | { if read -r l; then echo "$l"; cat; exit 1; fi; }
}

# The builtins that the frontend accepts, which the expansions may use: those
# of PLAN.md (Accepted language), and the float and double constants that
# the standard headers' macros expand to (docs/PREPROCESSING.md, Builtins
# in header macros: GCC's <float.h> defines INFINITY in C23 as
# (__builtin_inff ())). Any other builtin, like any other reserved name, is
# reported: the host compiler would accept it, but the frontend would not
# (Clang's <float.h> defines FLT_ROUNDS as (__builtin_flt_rounds()), which
# the frontend's own <float.h> replaces).
for b in va_list va_start va_arg va_end va_copy offsetof expect unreachable trap constant_p \
    bswap16 bswap32 bswap64 clz clzl clzll ctz ctzl ctzll popcount popcountl popcountll \
    fabs sqrt memcpy add_overflow sub_overflow mul_overflow \
    inf inff huge_val huge_valf nan nanf add_overflow_p sadd_overflow umulll_overflow \
    object_size dynamic_object_size va_arg_pack va_arg_pack_len __memcpy_chk __strcat_chk; do
  echo "__builtin_$b"
done > "$WORK/builtins.txt"

# Feature queries describe the frontend, not the host compiler: through the
# frontend, __has_builtin is 1 for every builtin of builtins.txt and 0 for
# builtins that only host compilers have, __has_extension is 1 for c_atomic
# only, and __has_feature is 0; all three are defined. The long double
# constants (__builtin_infl, __builtin_huge_vall, __builtin_nanl) are
# accepted where the frontend has long double values (binary64 on
# x86_64-linux-ldbl64, binary128 on aarch64-linux, x87 extended on
# x86_64-linux: every target), and __has_builtin is 1 for them there. Both preprocessors are asked.
# (The probe file has one line per query, `NAME VALUE`.)
{
  printf '#if defined __has_builtin && defined __has_extension && defined __has_feature\nlcf_defined 1\n#endif\n'
  for q in $(cat "$WORK/builtins.txt") __builtin_assume __builtin_c23_va_start __builtin_isgreater \
      __builtin_isnan __builtin_signbit __builtin_flt_rounds __builtin_bit_cast __builtin_infl \
      __builtin_huge_vall __builtin_nanl __builtin_tgmath __builtin_classify_type; do
    printf '#if __has_builtin(%s)\nlcf_has %s 1\n#else\nlcf_has %s 0\n#endif\n' "$q" "$q" "$q"
  done
  for q in 'extension(c_atomic)' 'feature(c_atomic)' 'feature(c_static_assert)' 'extension(c_generic_selections)'; do
    printf '#if __has_%s\nlcf_has %s 1\n#else\nlcf_has %s 0\n#endif\n' "$q" "$q" "$q"
  done
  # Clang's __building_module, which its own headers test (#213): 0.
  printf '#if defined __building_module && __building_module(_Builtin_stddef) == 0\nlcf_has building_module 0\n#endif\n'
  # It is the same function-like macro with both preprocessors: a bare
  # name is not replaced, and with an argument it is 0.
  printf '#define lcf_s(x) #x\n#define lcf_t(x) lcf_s(x)\nlcf_bm lcf_t(__building_module) lcf_t(__building_module(m))\n'
} > "$WORK/has.c"
{ echo "lcf_defined 1"
  sed 's/$/ 1/; s/^/lcf_has /' "$WORK/builtins.txt"
  for q in __builtin_assume __builtin_c23_va_start __builtin_isgreater __builtin_isnan \
      __builtin_signbit __builtin_flt_rounds __builtin_bit_cast; do
    echo "lcf_has $q 0"
  done
  ld=1
  for q in __builtin_infl __builtin_huge_vall __builtin_nanl; do echo "lcf_has $q $ld"; done
  for q in __builtin_tgmath __builtin_classify_type; do echo "lcf_has $q 0"; done
  echo "lcf_has extension(c_atomic) 1"
  for q in 'feature(c_atomic)' 'feature(c_static_assert)' 'extension(c_generic_selections)'; do
    echo "lcf_has $q 0"
  done
  echo "lcf_has building_module 0"
  echo 'lcf_bm "__building_module" "0"'
} > "$WORK/has.want"

fail=0
selfchecked=0
for cc in $CCS; do
  family=gcc
  macros=$("$cc" -dM -E -x c /dev/null)
  grep -q '^#define __clang__ ' <<< "$macros" && family=clang
  for std in c11 gnu23; do
    for cpp in internal external; do
    if ! "$BIN" --target="$TARGET" --cc="$cc" --cpp=$cpp -std=$std -E "$WORK/has.c" > "$WORK/has.i" 2> "$WORK/err.txt" \
        || [ -s "$WORK/err.txt" ]; then
      echo "FAIL [$cc $std $cpp] feature queries:"; head -5 "$WORK/err.txt"; fail=1
    elif ! diff <(grep '^lcf_' "$WORK/has.i") "$WORK/has.want" > "$WORK/diff.txt"; then
      echo "FAIL [$cc $std $cpp] feature queries describe the host, not the frontend:"
      head -10 "$WORK/diff.txt"; fail=1
    else
      echo "ok [$cc $std $cpp] $(grep -c '^lcf_has' "$WORK/has.want") feature queries describe the frontend"
    fi
    done
  done
  for std in c11 c17 c23 gnu11 gnu17 gnu23; do
    hoststd=$std
    case $std in
      *23) "$cc" -std=$std -E -x c /dev/null -o /dev/null 2> /dev/null || hoststd=${std%23}2x;;
    esac
    for bfp in 0 1; do
      tag="$cc $TARGET $std"; [ $bfp = 1 ] && tag="$tag BFP"
      probe $bfp > "$WORK/p.c"
      if ! env -u CPATH -u C_INCLUDE_PATH "$cc" -std=$hoststd -w -include "$WORK/prelude.h" \
          "$WORK/p.c" -o "$WORK/native" 2> "$WORK/err.txt"; then
        echo "FAIL [$tag] the native probe does not compile:"; head -5 "$WORK/err.txt"; fail=1; continue
      fi
      ${RUN[@]+"${RUN[@]}"} "$WORK/native" > "$WORK/native.txt"
      if ! "$BIN" --target="$TARGET" --cc="$cc" -std=$std -E "$WORK/p.c" > "$WORK/p.i" 2> "$WORK/err.txt" \
          || [ -s "$WORK/err.txt" ]; then
        echo "FAIL [$tag] preprocessing the probe:"; head -5 "$WORK/err.txt"; fail=1; continue
      fi
      frontend_program "$WORK/p.i" > "$WORK/f.c"
      # No reserved identifier may remain in the expansions: the host
      # compiler would expand its own macro of that name.
      left=$(grep -v '^#' "$WORK/f.c" | sed 's/"[^"]*"//g' | grep -oE '\b_[A-Z_][A-Za-z0-9_]*' |
        grep -vxE '_Generic|_Bool' | grep -vxF -f "$WORK/builtins.txt" | sort -u | tr '\n' ' ' ||
        true)
      if [ -n "$left" ]; then
        echo "FAIL [$tag] the frontend's expansions leave undefined names: $left"; fail=1; continue
      fi
      if ! "$cc" -std=$hoststd -w -x c "$WORK/f.c" -o "$WORK/front" 2> "$WORK/err.txt"; then
        echo "FAIL [$tag] the frontend's expansions do not compile:"
        grep -E 'error' "$WORK/err.txt" | head -10; fail=1; continue
      fi
      ${RUN[@]+"${RUN[@]}"} "$WORK/front" > "$WORK/front.txt"
      if ! compare $family "$WORK/native.txt" "$WORK/front.txt" > "$WORK/diff.txt"; then
        echo "FAIL [$tag] values differ:"; cat "$WORK/diff.txt"; fail=1; continue
      fi
      # Mutation self-check, once: a changed value and a missing macro are
      # reported.
      if [ $selfchecked = 0 ]; then
        selfchecked=1
        sed 's/^INT_MAX int .*/INT_MAX int 0x1p+0/' "$WORK/front.txt" > "$WORK/mut.txt"
        compare $family "$WORK/native.txt" "$WORK/mut.txt" > /dev/null &&
          { echo "FAIL [$tag] self-check: a changed INT_MAX is not reported"; fail=1; }
        grep -v '^FLT_RADIX ' "$WORK/front.txt" > "$WORK/mut.txt"
        compare $family "$WORK/native.txt" "$WORK/mut.txt" > /dev/null &&
          { echo "FAIL [$tag] self-check: a missing FLT_RADIX is not reported"; fail=1; }
      fi
      echo "ok [$tag] $(wc -l < "$WORK/native.txt") macro values agree"
    done
  done
done
[ $selfchecked = 1 ] || { echo "FAIL: the mutation self-check did not run"; fail=1; }
exit $fail
