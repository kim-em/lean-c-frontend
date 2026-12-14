/* emitc-target: x86_64-linux. Floating constants on the --emit=c path that
   keeps file-scope asm in place among the objects (fileScopeOrder): float,
   double and complex objects before and after file-scope asm, and a
   block-scope static (output at the end), with patterns that print
   differently from their neighbours: -0, subnormals, the ends of the
   ranges, infinities, a NaN, and an f literal that rounds directly to
   binary32 (through binary64 it would be 1.0f). The bit patterns are
   printed, so the round trip must reproduce each exactly. The interpreter
   reports the program as unsupported (tests/interp/run.sh). */
#include <stdio.h>
#include <string.h>

float f_direct = 1.00000005960464477539062501f;
double d_negzero = -0.0;
__asm__(".data\n\t.globl lcf_mark1\nlcf_mark1:\t.long 1\n\t.previous");
float f_sub = 0x1p-149f;
float f_max = 3.40282346638528859812e+38f;
double d_sub = 4.9406564584124654e-324;
double d_max = 1.7976931348623157e308;
__asm__(".data\n\t.globl lcf_mark2\nlcf_mark2:\t.long 2\n\t.previous");
double d_inf = __builtin_inf();
float f_ninf = -__builtin_inff();
double d_nan = __builtin_nan("");
float _Complex fc = 1.5f + 0x1p-130fi;
double _Complex dc = -0.0 - 2.5i;
__asm__(".data\n\t.globl lcf_mark3\nlcf_mark3:\t.long 3\n\t.previous");
const double d_tenth = 0.1;

static void pf(const char *n, float x) {
  unsigned u; memcpy(&u, &x, sizeof u); printf("%s %08x\n", n, u);
}
static void pd(const char *n, double x) {
  unsigned long long u; memcpy(&u, &x, sizeof u); printf("%s %016llx\n", n, u);
}

int main(void) {
  static double s_local = 2.2250738585072014e-308;
  static float s_flocal = -0x1.fffffep-127f;
  extern int lcf_mark1, lcf_mark2, lcf_mark3;
  pf("f_direct", f_direct); pd("d_negzero", d_negzero); pf("f_sub", f_sub);
  pf("f_max", f_max); pd("d_sub", d_sub); pd("d_max", d_max); pd("d_inf", d_inf);
  pf("f_ninf", f_ninf); printf("d_nan %d\n", d_nan != d_nan);
  pf("fc.re", __real__ fc); pf("fc.im", __imag__ fc);
  pd("dc.re", __real__ dc); pd("dc.im", __imag__ dc); pd("d_tenth", d_tenth);
  pd("s_local", s_local); pf("s_flocal", s_flocal);
  printf("marks %d %d %d\n", lcf_mark1, lcf_mark2, lcf_mark3);
  return 0;
}
