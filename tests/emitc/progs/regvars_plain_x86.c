/* emitc-target: x86_64-linux. GCC local explicit register variables used
   only as ordinary objects (no asm): the interpreter runs them as ordinary
   automatic objects (docs/AST.md, Inline assembly). Values that live across
   a call are in callee-saved registers (rbx, r12-r15): GCC keeps a register
   variable in its register, which a call may clobber otherwise (GCC manual,
   Local Register Variables). */
#include <stdio.h>

static long tri(long n) {
  register long acc __asm__("r12") = 0;
  for (register long i __asm__("r13") = 1; i <= n; i++) acc += i;
  return acc;
}

static unsigned mix(unsigned x) {
  register unsigned h __asm__("ebx") = x;
  h ^= h >> 3;
  h *= 2654435761u;
  return h;
}

static double scale(double d) {
  register double s __asm__("xmm6") = d;
  s = s * 4 + 0.5;
  return s;
}

int main(void) {
  register int count __asm__("r14") = 0;
  register const char *p __asm__("r15") = "explicit";
  while (*p++) count++;
  printf("tri %ld, mix %u, scale %g, count %d\n", tri(10), mix(12345), scale(2.0), count);
  return count == 8 ? 0 : 1;
}
