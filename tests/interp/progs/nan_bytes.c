/* The bytes of NaNs whose payloads C fixes (docs/INTERP.md, Floating
   point): NaNs built from their bits, quiet and signalling, of both signs,
   then copied (assignment, a struct copy, a call's argument and result, a
   volatile load), passed through the exact operations (-x, fabs, copysign,
   a conversion to the operand's own type, conj, -z, __builtin_complex,
   __real__ and __imag__), __builtin_nan ("") and NAN, and static
   initialisers. Of float, double and long double in the target's format
   (x87 extended: its 10 bytes, not its padding; binary128; binary64 with
   -mlong-double-64). Each value's bytes are printed, so the interpreter's
   must be GCC's. No operation here has a free result. */
#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

#if __LDBL_MANT_DIG__ == 64
#define LDBYTES 10
#else
#define LDBYTES ((int)sizeof(long double))
#endif

static void show(const char *what, const void *p, int n) {
  const unsigned char *c = p;
  printf("%s", what);
  for (int i = n - 1; i >= 0; i--) printf("%s%02x", i == n - 1 ? " " : "", c[i]);
  printf("\n");
}

static float fbits(unsigned int u) { float f; memcpy(&f, &u, 4); return f; }
static double dbits(unsigned long long u) { union { unsigned long long u; double d; } v = { u }; return v.d; }
static long double lbits(unsigned long long lo, unsigned long long hi) {
  union { long double f; unsigned char c[sizeof(long double)]; } v;
  memset(v.c, 0, sizeof v.c);
  for (int i = 0; i < LDBYTES; i++)
    v.c[i] = (unsigned char)(i < 8 ? lo >> (8 * i) : hi >> (8 * (i - 8)));
  return v.f;
}

static float fid(float x) { return x; }
static double did(double x) { return x; }
static long double lid(long double x) { return x; }

struct S { char c; double d; float f; long double l; };

static float sf = NAN;
static float sfn = -NAN;
static double sd = __builtin_nan("");
static double sdn = -__builtin_nan("");
static long double sl = __builtin_nanl("");
static double _Complex sz = __builtin_complex(1.0, -__builtin_nan(""));

static const unsigned int fnan[] = { 0x7fc00000u, 0xffc00001u, 0x7f800001u, 0xff812345u, 0x7fffffffu };
static const unsigned long long dnan[] = {
  0x7ff8000000000000ull, 0xfff8000000000001ull, 0x7ff0000000000001ull, 0xfff123456789abcdull,
  0x7fffffffffffffffull };
#if __LDBL_MANT_DIG__ == 64
static const unsigned long long lnan[][2] = {
  { 0xc000000000000000ull, 0x7fff }, { 0xc000000000000001ull, 0xffff }, { 0x8000000000000001ull, 0x7fff },
  { 0x8123456789abcdefull, 0xffff }, { 0xffffffffffffffffull, 0x7fff } };
#elif __LDBL_MANT_DIG__ == 113
static const unsigned long long lnan[][2] = {
  { 0, 0x7fff800000000000ull }, { 1, 0xffff800000000000ull }, { 1, 0x7fff000000000000ull },
  { 0x0123456789abcdefull, 0xffff012345678912ull }, { 0xffffffffffffffffull, 0x7fffffffffffffffull } };
#else
static const unsigned long long lnan[][2] = {
  { 0x7ff8000000000000ull, 0 }, { 0xfff8000000000001ull, 0 }, { 0x7ff0000000000001ull, 0 },
  { 0xfff123456789abcdull, 0 }, { 0x7fffffffffffffffull, 0 } };
#endif

int main(void) {
  for (unsigned i = 0; i < sizeof fnan / sizeof fnan[0]; i++) {
    volatile float v = fbits(fnan[i]);
    float x = v, y = x, n = -x, a = __builtin_fabsf(x), c = __builtin_copysignf(x, -1.0f);
    float p = __builtin_copysignf(x, 1.0f), o = (float)x, r = fid(x);
    struct S s = { 0 }, t;
    s.f = x; t = s;
    printf("f%u", i); show("", &x, 4);
    show(" =", &y, 4); show(" -", &n, 4); show(" fabs", &a, 4); show(" copysign-", &c, 4);
    show(" copysign+", &p, 4); show(" (float)", &o, 4); show(" call", &r, 4); show(" struct", &t.f, 4);
  }
  for (unsigned i = 0; i < sizeof dnan / sizeof dnan[0]; i++) {
    volatile double v = dbits(dnan[i]);
    double x = v, y = x, n = -x, a = __builtin_fabs(x), c = __builtin_copysign(x, -1.0);
    double p = __builtin_copysign(x, 1.0), o = (double)x, r = did(x);
    struct S s = { 0 }, t;
    s.d = x; t = s;
    printf("d%u", i); show("", &x, 8);
    show(" =", &y, 8); show(" -", &n, 8); show(" fabs", &a, 8); show(" copysign-", &c, 8);
    show(" copysign+", &p, 8); show(" (double)", &o, 8); show(" call", &r, 8); show(" struct", &t.d, 8);
    /* Complex values with a NaN part: the parts' bytes are the NaN's. */
    double _Complex z = __builtin_complex(x, 2.0), w = __builtin_complex(1.0, x);
    double _Complex cz = conj(w), mz = -z;
    double re = __real__ z, im = __imag__ w, ci = cimag(cz), mr = creal(mz);
    show(" re", &re, 8); show(" im", &im, 8); show(" conj", &ci, 8); show(" -z", &mr, 8);
    show(" z", &z, 16);
    float _Complex fz = __builtin_complex((float)2.0f, fbits(fnan[i]));
    show(" fz", &fz, 8);
  }
  for (unsigned i = 0; i < sizeof lnan / sizeof lnan[0]; i++) {
    volatile long double v = lbits(lnan[i][0], lnan[i][1]);
    long double x = v, y = x, n = -x, a = __builtin_fabsl(x), c = __builtin_copysignl(x, -1.0L);
    long double p = __builtin_copysignl(x, 1.0L), o = (long double)x, r = lid(x);
    struct S s = { 0 }, t;
    s.l = x; t = s;
    printf("l%u", i); show("", &x, LDBYTES);
    show(" =", &y, LDBYTES); show(" -", &n, LDBYTES); show(" fabs", &a, LDBYTES);
    show(" copysign-", &c, LDBYTES); show(" copysign+", &p, LDBYTES); show(" (long double)", &o, LDBYTES);
    show(" call", &r, LDBYTES); show(" struct", &t.l, LDBYTES);
  }
  /* The NaNs GCC's __builtin_nan ("") and glibc's NAN give: the positive
     quiet NaN with an empty payload; negated, the sign flipped. */
  float f1 = NAN, f2 = -NAN, f3 = __builtin_nanf("");
  double d1 = __builtin_nan(""), d2 = -__builtin_nan(""), d3 = __builtin_copysign(__builtin_nan(""), -1.0);
  long double l1 = __builtin_nanl(""), l2 = -__builtin_nanl("");
  show("NAN", &f1, 4); show("-NAN", &f2, 4); show("nanf", &f3, 4);
  show("nan", &d1, 8); show("-nan", &d2, 8); show("copysign(nan, -1)", &d3, 8);
  show("nanl", &l1, LDBYTES); show("-nanl", &l2, LDBYTES);
  show("static NAN", &sf, 4); show("static -NAN", &sfn, 4); show("static nan", &sd, 8);
  show("static -nan", &sdn, 8); show("static nanl", &sl, LDBYTES); show("static complex", &sz, 16);
  return 0;
}
