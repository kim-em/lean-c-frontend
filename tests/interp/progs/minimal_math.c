/* lean-cfront: -std=gnu17 --minimal-math */
/* The minimal <math.h> (docs/PREPROCESSING.md, The frontend's headers),
   which the option on the first line selects (the test runners pass it to
   the frontend):
   isnan and signbit on float, double and long double values built from
   their bits (zeros, numbers, the smallest and largest normal numbers,
   denormals, infinities; for x87 long double also pseudo-denormals),
   signbit also on NaNs (quiet and signalling, both signs, several
   payloads) and on the x87 encodings no operation produces, against GCC's
   builtins (glibc's macros). isnan of a NaN reads its payload, which the
   interpreter does not allow (unsupported nan-payload): it is
   tests/emitc/progs/minimal_math_nan.c, which the --emit=c round trip runs. */
#include <math.h>
#include <stdio.h>

static float fbits(unsigned int u) { union { unsigned int u; float f; } v = { u }; return v.f; }
static double dbits(unsigned long long u) { union { unsigned long long u; double d; } v = { u }; return v.d; }
/* A long double from its bytes, little-endian: `lo` is bytes 0 to 7, `hi`
   bytes 8 and up (none for a binary64 long double). */
static long double lbits(unsigned long long lo, unsigned long long hi) {
  union { long double f; unsigned char c[sizeof(long double)]; } v;
  for (unsigned i = 0; i < sizeof v.c; i++)
    v.c[i] = (unsigned char)(i < 8 ? lo >> (8 * i) : hi >> (8 * (i - 8)));
  return v.f;
}

static const unsigned int fnum[] = {
  0x00000000u, 0x80000000u, 0x3f800000u, 0xbf800000u, 0x00800000u, 0x80800000u, 0x00000001u,
  0x007fffffu, 0x807fffffu, 0x7f7fffffu, 0xff7fffffu, 0x7f000000u, 0x7f800000u, 0xff800000u };
static const unsigned int fnan[] = {
  0x7fc00000u, 0xffc00000u, 0x7f800001u, 0xff800001u, 0x7fbfffffu, 0x7fc00001u, 0xffffffffu,
  0x7fffffffu };
static const unsigned long long dnum[] = {
  0x0000000000000000ull, 0x8000000000000000ull, 0x3ff0000000000000ull, 0xbff0000000000000ull,
  0x0010000000000000ull, 0x0000000000000001ull, 0x000fffffffffffffull, 0x800fffffffffffffull,
  0x7fefffffffffffffull, 0xffefffffffffffffull, 0x7fe0000000000000ull, 0x7ff0000000000000ull,
  0xfff0000000000000ull };
static const unsigned long long dnan[] = {
  0x7ff8000000000000ull, 0xfff8000000000000ull, 0x7ff0000000000001ull, 0xfff0000000000001ull,
  0x7ff7ffffffffffffull, 0x7ff8000000000001ull, 0xffffffffffffffffull, 0x7fffffff00000000ull };
#if __LDBL_MANT_DIG__ == 64
/* x87: lo is the significand (bit 63 the integer bit), hi the sign and
   the exponent. */
static const unsigned long long lnum[][2] = {
  { 0, 0 }, { 0, 0x8000 }, { 0x8000000000000000ull, 0x3fff }, { 0x8000000000000000ull, 0xbfff },
  { 1, 0 }, { 0x7fffffffffffffffull, 0x8000 }, { 0x8000000000000000ull, 0x0001 },
  { 0xffffffffffffffffull, 0x7ffe }, { 0xffffffffffffffffull, 0xfffe },
  { 0x8000000000000000ull, 0x7fff }, { 0x8000000000000000ull, 0xffff },
  /* Pseudo-denormals: a number's value. */
  { 0x8000000000000000ull, 0 }, { 0xffffffffffffffffull, 0x8000 } };
static const unsigned long long lnan[][2] = {
  { 0xc000000000000000ull, 0x7fff }, { 0xc000000000000000ull, 0xffff },
  { 0x8000000000000001ull, 0x7fff }, { 0xbfffffffffffffffull, 0xffff },
  { 0xffffffffffffffffull, 0x7fff },
  /* Pseudo-infinities, pseudo-NaNs and unnormals. */
  { 0, 0x7fff }, { 0, 0xffff }, { 0x4000000000000000ull, 0x7fff }, { 1, 0xffff },
  { 0x4000000000000000ull, 0x3fff }, { 0x7fffffffffffffffull, 0xc000 }, { 0, 0x0001 } };
#elif __LDBL_MANT_DIG__ == 113
/* binary128: lo is bytes 0 to 7 of the significand, hi the sign, the
   exponent and the significand's high 48 bits. */
static const unsigned long long lnum[][2] = {
  { 0, 0 }, { 0, 0x8000000000000000ull }, { 0, 0x3fff000000000000ull },
  { 0, 0xbfff000000000000ull }, { 1, 0 }, { 0xffffffffffffffffull, 0x8000ffffffffffffull },
  { 0, 0x0001000000000000ull }, { 0xffffffffffffffffull, 0x7ffeffffffffffffull },
  { 0xffffffffffffffffull, 0xfffeffffffffffffull },
  { 0, 0x7fff000000000000ull }, { 0, 0xffff000000000000ull } };
static const unsigned long long lnan[][2] = {
  { 0, 0x7fff800000000000ull }, { 0, 0xffff800000000000ull }, { 1, 0x7fff000000000000ull },
  { 1, 0xffff000000000000ull }, { 0, 0x7fff000000000001ull },
  { 0xffffffffffffffffull, 0x7fff7fffffffffffull }, { 0xffffffffffffffffull, 0xffffffffffffffffull },
  { 0x8000000000000000ull, 0x7fff000000000000ull } };
#else
/* binary64. */
static const unsigned long long lnum[][2] = {
  { 0, 0 }, { 0x8000000000000000ull, 0 }, { 1, 0 }, { 0x800fffffffffffffull, 0 },
  { 0x7fefffffffffffffull, 0 }, { 0x7ff0000000000000ull, 0 }, { 0xfff0000000000000ull, 0 } };
static const unsigned long long lnan[][2] = {
  { 0x7ff8000000000000ull, 0 }, { 0xfff0000000000001ull, 0 }, { 0xffffffffffffffffull, 0 } };
#endif

int main(void) {
  for (unsigned i = 0; i < sizeof fnum / sizeof fnum[0]; i++) {
    volatile float x = fbits(fnum[i]);
    printf("f %08x %d %d\n", fnum[i], isnan(x) != 0, signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof fnan / sizeof fnan[0]; i++) {
    volatile float x = fbits(fnan[i]);
    printf("f %08x sign %d\n", fnan[i], signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof dnum / sizeof dnum[0]; i++) {
    volatile double x = dbits(dnum[i]);
    printf("d %016llx %d %d\n", dnum[i], isnan(x) != 0, signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof dnan / sizeof dnan[0]; i++) {
    volatile double x = dbits(dnan[i]);
    printf("d %016llx sign %d\n", dnan[i], signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof lnum / sizeof lnum[0]; i++) {
    volatile long double x = lbits(lnum[i][0], lnum[i][1]);
    printf("l %llx %016llx %d %d\n", lnum[i][1], lnum[i][0], isnan(x) != 0, signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof lnan / sizeof lnan[0]; i++) {
    volatile long double x = lbits(lnan[i][0], lnan[i][1]);
    printf("l %llx %016llx sign %d\n", lnan[i][1], lnan[i][0], signbit(x) != 0);
  }
  /* Computed values, conversions, and one evaluation of the argument. */
  volatile double z = 0.0, one = 1.0;
  double v[] = { one / z, -one / z, -z, one * 0x1p-1074 };
  int n = 0, m = 1;
  int a = isnan(v[n++]), b = signbit(v[m++]) != 0;
  printf("c %d %d %d %d %d\n", a, isnan((float)v[1]) != 0, b,
         signbit((long double)v[2]) != 0, isnan((long double)v[3]) != 0);
  printf("n %d %d %d %d\n", n, m, signbit(-0.0f) != 0, signbit(z / -one) != 0);
  return 0;
}
