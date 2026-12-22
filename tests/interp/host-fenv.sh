#!/usr/bin/env bash
# The host's floating-point environment (#128; docs/INTERP.md, The host's
# floating-point environment). The frontend's binary32 and binary64
# arithmetic is lean-hardware-float's integer implementation, never the
# host FPU (LeanCFrontend/Float/Host.lean), so no result may depend on the
# host's rounding mode or flush-to-zero controls. Under an LD_PRELOAD
# library whose constructor changes them before the frontend starts (round
# upward, downward, toward zero, flush to zero, and on x86-64
# denormals-are-zero), each check requires:
#  - `lean-cfront --run` of a program whose results differ in each of those
#    states to give the output of a default run, with nothing on stderr;
#  - the unit-test suite `host floating-point environment`
#    (tests/LeanCFrontendTests/HostFenv.lean: known answers of every
#    compiled FloatBits operation that has a native path in the library,
#    fma included, on both targets) to pass (`tests --suite`, so `lake test`
#    must have built the test runner).
# The preload library and the program are written here, so that the corpus
# suites do not see them.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
BIN="${LEAN_CFRONT:-$ROOT/.lake/build/bin/lean-cfront}"
TESTS="${CFRONTEND_TESTS:-$ROOT/.lake/build/bin/tests}"
GCC="${GCC:-gcc}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/preload.c" <<'C'
#include <fenv.h>
#include <stdlib.h>
#include <string.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif
__attribute__((constructor)) static void set_host_fenv(void) {
  const char *m = getenv("LCF_HOST_FENV");
  if (!m) return;
  if (!strcmp(m, "upward")) fesetround(FE_UPWARD);
  else if (!strcmp(m, "downward")) fesetround(FE_DOWNWARD);
  else if (!strcmp(m, "towardzero")) fesetround(FE_TOWARDZERO);
#if defined(__x86_64__)
  else if (!strcmp(m, "ftz")) _mm_setcsr(_mm_getcsr() | 0x8000);
  else if (!strcmp(m, "daz")) _mm_setcsr(_mm_getcsr() | 0x0040);
#elif defined(__aarch64__)
  else if (!strcmp(m, "ftz")) __builtin_aarch64_set_fpcr(__builtin_aarch64_get_fpcr() | (1u << 24));
#endif
}
C
cat > "$work/prog.c" <<'C'
#include <stdio.h>
int main(void) {
  volatile double one = 1.0, tiny = 0x1p-53, t3 = 0x3p-54, mn = 0x1p-1022, sub = 0x1p-1074;
  volatile float onef = 1.0f, tinyf = 0x1p-24f, t3f = 0x3p-25f, mnf = 0x1p-126f;
  volatile long long big = 9007199254740993LL;
  /* Each rounds differently in a mode other than to nearest, or with
     subnormals flushed (fma and the AArch64 target are in the unit suite,
     since the CLI has no fma and needs a cross compiler for AArch64). */
  printf("%a %a %a %a %a\n", one + tiny, -one - tiny, one + t3, mn * 0.5, sub + sub);
  printf("%a %a %a %a\n", (double)(onef + tinyf), (double)(-onef - tinyf),
         (double)(onef + t3f), (double)(mnf * 0.5f));
  printf("%a %a %a %a\n", one / 3.0, __builtin_sqrt(2.0 * one), one * one + tiny,
         (double)big);
  printf("%a %a\n", (double)(onef / 3.0f), (double)(float)big);
  return 0;
}
C
if ! "$GCC" -shared -fPIC -O2 -o "$work/preload.so" "$work/preload.c" -lm 2> "$work/gcc.err"; then
  echo "FAIL host-fenv: $GCC cannot build the preload library:"; head -5 "$work/gcc.err"; exit 1
fi
modes="upward downward towardzero ftz"
case $(uname -m) in x86_64) modes="$modes daz";; esac
fail=0; pass=0; total=0
timeout 120 "$BIN" -w --run "$work/prog.c" > "$work/want" 2> "$work/want.err"
if ! grep -q '^observation 1: exit 0' "$work/want" || [ -s "$work/want.err" ]; then
  echo "FAIL host-fenv: the default run fails:"; head -5 "$work/want" "$work/want.err"; exit 1
fi
if [ ! -x "$TESTS" ]; then
  echo "FAIL host-fenv: no test runner at $TESTS (run lake test first)"; exit 1
fi
for m in default $modes; do
  total=$((total+1))
  LCF_HOST_FENV=$m LD_PRELOAD="$work/preload.so" timeout 120 "$BIN" -w --run "$work/prog.c" \
    > "$work/got" 2> "$work/got.err"
  if cmp -s "$work/want" "$work/got" && [ ! -s "$work/got.err" ]; then pass=$((pass+1))
  else
    echo "FAIL host-fenv $m: the run differs from the default one"
    diff "$work/want" "$work/got" | head -5; head -3 "$work/got.err"; fail=1
  fi
  total=$((total+1))
  if LCF_HOST_FENV=$m LD_PRELOAD="$work/preload.so" timeout 300 "$TESTS" \
      --suite "host floating-point environment" > "$work/unit" 2>&1; then pass=$((pass+1))
  else
    echo "FAIL host-fenv $m: the unit suite fails:"; grep FAIL "$work/unit" | head -5; fail=1
  fi
done
echo "host floating-point environment: $pass/$total checks give the default results"
exit $fail
