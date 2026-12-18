#!/usr/bin/env bash
# The encodings of the exact operations on signalling NaNs and on an x87
# pseudo-NaN (#127), against GCC: -x, fabs, copysign, conj, -z and a
# conversion to the operand's own type give exactly one permitted result,
# so the interpreter reports them forced. tests/interp/progs/snan_exact.c
# compares their classification and signs with GCC; this script compiles
# the same operations with $GCC (-O0) and compares their result bytes (the
# 10 bytes of an x87 value, not its padding) with the encodings the
# frontend gives, which the unit suite `exact operations on NaNs`
# (tests/LeanCFrontendTests/Float.lean) checks; and the interpreter, which
# lets the program read the NaNs' bytes (docs/INTERP.md, Floating point),
# must run it to `exit 0` with no free result (`floating: forced`), in
# every observation. LEAN_CFRONT names the frontend (default the built one).
set -uo pipefail
GCC="${GCC:-gcc}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/exact.c" <<'C'
#include <complex.h>
#include <stdio.h>
#include <string.h>
static int bad = 0;
static void same(const char *what, const void *got, const void *want, size_t n) {
  if (memcmp(got, want, n) != 0) { printf("FAIL exact-nan: %s\n", what); bad = 1; }
}
int main(void) {
  unsigned long long u = 0x7ff0000000000001ULL, un = 0xfff0000000000001ULL;
  unsigned v = 0x7f800001u, vn = 0xff800001u;
  double x; float f;
  memcpy(&x, &u, 8); memcpy(&f, &v, 4);
  double n = -x, a = __builtin_fabs(n), c = __builtin_copysign(x, n), s = (double)x;
  float nf = -f, af = __builtin_fabsf(nf), cf = __builtin_copysignf(f, nf), sf = (float)f;
  same("-x", &n, &un, 8); same("fabs", &a, &u, 8); same("copysign", &c, &un, 8);
  same("(double)x", &s, &u, 8);
  same("-f", &nf, &vn, 4); same("fabsf", &af, &v, 4); same("copysignf", &cf, &vn, 4);
  same("(float)f", &sf, &v, 4);
  double _Complex z = 1.0;
  __imag__ z = x;
  double _Complex w = conj(z), mz = -z;
  double wi = __imag__ w, mzi = __imag__ mz;
  same("conj", &wi, &un, 8); same("-z", &mzi, &un, 8);
  /* x87: little-endian 10-byte encodings, then 6 padding bytes ignored */
  unsigned char xs[10] = {1, 0, 0, 0, 0, 0, 0, 0x80, 0xff, 0x7f};
  unsigned char xsn[10] = {1, 0, 0, 0, 0, 0, 0, 0x80, 0xff, 0xff};
  unsigned char xp[10] = {1, 0, 0, 0, 0, 0, 0, 0, 0xff, 0x7f};
  unsigned char xpn[10] = {1, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff};
  long double lx = 0, ly = 0;
  memcpy(&lx, xs, 10); memcpy(&ly, xp, 10);
  long double ln = -lx, la = __builtin_fabsl(ln), ls = (long double)lx;
  long double lyn = -ly, lc = __builtin_copysignl(ly, ln), lt = (long double)ly;
  same("-x (x87)", &ln, xsn, 10); same("fabsl", &la, xs, 10); same("(long double)x", &ls, xs, 10);
  same("-y (pseudo-NaN)", &lyn, xpn, 10); same("copysignl (pseudo-NaN)", &lc, xpn, 10);
  same("(long double)y (pseudo-NaN)", &lt, xp, 10);
  return bad;
}
C
if ! "$GCC" -O0 -w "$work/exact.c" -o "$work/exact" 2> "$work/err"; then
  echo "FAIL exact-nan: $GCC cannot compile the program:"; head -5 "$work/err"; exit 1
fi
if "$work/exact"; then echo "exact-nan: 16 encodings agree with $GCC"; else exit 1; fi
BIN="${LEAN_CFRONT:-$(cd "$(dirname "$0")/../.." && pwd)/.lake/build/bin/lean-cfront}"
timeout 300 "$BIN" -w --run "$work/exact.c" > "$work/run.out" 2> "$work/run.err"
if sed -n 2p "$work/run.out" | grep -qx 'floating: forced' &&
    ! grep '^observation' "$work/run.out" | grep -qv ': exit 0$' &&
    grep -q '^observation 1: exit 0$' "$work/run.out" && ! grep -q 'FAIL' "$work/run.out"; then
  echo "exact-nan: the interpreter gives the 16 encodings, forced"
else
  echo "FAIL exact-nan: the interpreter's run:"; head -5 "$work/run.out"; head -3 "$work/run.err"; exit 1
fi
