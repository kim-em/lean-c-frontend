/* lean-cfront: -std=gnu17 --minimal-math */
/* The minimal <math.h> (docs/PREPROCESSING.md, The frontend's headers),
   which the option on the first line selects (the test runners pass it to
   the frontend):
   isnan and signbit of NaNs, quiet and signalling, of both signs and
   several payloads, of float, double and long double, built from their
   bits and computed, and of the x87 encodings that no operation produces
   (pseudo-infinities, pseudo-NaNs, unnormals), which GCC's comparisons
   see as NaNs. The --emit=c output, which defines the header's functions,
   must print what GCC's builtins (glibc's macros) print, and so must the
   interpreter, which reads the NaNs' payload bytes as isnan does (the
   computed NaNs' payloads are free, and nothing printed depends on them);
   tests/interp/progs/minimal_math.c has the other values. */
#include <math.h>
#include <stdio.h>

static float fbits(unsigned int u) { union { unsigned int u; float f; } v = { u }; return v.f; }
static double dbits(unsigned long long u) { union { unsigned long long u; double d; } v = { u }; return v.d; }
static long double lbits(unsigned long long lo, unsigned long long hi) {
  union { long double f; unsigned char c[sizeof(long double)]; } v;
  for (unsigned i = 0; i < sizeof v.c; i++)
    v.c[i] = (unsigned char)(i < 8 ? lo >> (8 * i) : hi >> (8 * (i - 8)));
  return v.f;
}

static const unsigned int fnan[] = {
  0x7fc00000u, 0xffc00000u, 0x7f800001u, 0xff800001u, 0x7fbfffffu, 0x7fc00001u, 0xffffffffu,
  0x7fffffffu, 0x7f800100u, 0x7f810000u };
static const unsigned long long dnan[] = {
  0x7ff8000000000000ull, 0xfff8000000000000ull, 0x7ff0000000000001ull, 0xfff0000000000001ull,
  0x7ff7ffffffffffffull, 0x7ff8000000000001ull, 0xffffffffffffffffull, 0x7fffffff00000000ull,
  0x7ff0000100000000ull, 0x7ff1000000000000ull };
#if __LDBL_MANT_DIG__ == 64
static const unsigned long long lnan[][2] = {
  { 0xc000000000000000ull, 0x7fff }, { 0xc000000000000000ull, 0xffff },
  { 0x8000000000000001ull, 0x7fff }, { 0xbfffffffffffffffull, 0xffff },
  { 0xffffffffffffffffull, 0x7fff }, { 0x8000000100000000ull, 0x7fff },
  { 0, 0x7fff }, { 0, 0xffff }, { 0x4000000000000000ull, 0x7fff }, { 1, 0xffff },
  { 0x4000000000000000ull, 0x3fff }, { 0x7fffffffffffffffull, 0xc000 }, { 0, 0x0001 },
  { 0x7fffffffffffffffull, 0x7ffe } };
#elif __LDBL_MANT_DIG__ == 113
static const unsigned long long lnan[][2] = {
  { 0, 0x7fff800000000000ull }, { 0, 0xffff800000000000ull }, { 1, 0x7fff000000000000ull },
  { 1, 0xffff000000000000ull }, { 0, 0x7fff000000000001ull },
  { 0xffffffffffffffffull, 0x7fff7fffffffffffull }, { 0xffffffffffffffffull, 0xffffffffffffffffull },
  { 0x8000000000000000ull, 0x7fff000000000000ull }, { 0, 0x7fff000100000000ull } };
#else
static const unsigned long long lnan[][2] = {
  { 0x7ff8000000000000ull, 0 }, { 0xfff0000000000001ull, 0 }, { 0xffffffffffffffffull, 0 },
  { 0x7ff0000000000001ull, 0 } };
#endif

int main(void) {
  for (unsigned i = 0; i < sizeof fnan / sizeof fnan[0]; i++) {
    volatile float x = fbits(fnan[i]);
    printf("f %08x %d %d\n", fnan[i], isnan(x) != 0, signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof dnan / sizeof dnan[0]; i++) {
    volatile double x = dbits(dnan[i]);
    printf("d %016llx %d %d\n", dnan[i], isnan(x) != 0, signbit(x) != 0);
  }
  for (unsigned i = 0; i < sizeof lnan / sizeof lnan[0]; i++) {
    volatile long double x = lbits(lnan[i][0], lnan[i][1]);
    printf("l %llx %016llx %d %d\n", lnan[i][1], lnan[i][0], isnan(x) != 0, signbit(x) != 0);
  }
  /* NaNs computed at run time: which NaN C leaves open, so only isnan and
     the sign relation of a NaN and its negation are printed. */
  volatile double z = 0.0, inf = 1.0 / z;
  double q = z / z;
  long double lq = (long double)z / z;
  float fq = (float)(inf - inf);
  printf("q %d %d %d %d\n", isnan(q) != 0, isnan(-q) != 0, signbit(q) != signbit(-q),
         isnan((float)q) != 0);
  printf("r %d %d %d %d\n", isnan(lq) != 0, signbit(lq) != signbit(-lq), isnan(fq) != 0,
         isnan(inf * z) != 0);
  return 0;
}
