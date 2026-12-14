/* GNU asm forms of milestone 13: register-or-memory outputs of aggregates
   in memory, immediates among an output's places (dropped), templates
   whose bytes are not UTF-8, and on x86-64 symbolic immediates, the
   punctuation operands and clobbers that leave an input an immediate. Not
   run (tests/asm/x86_64-linux/forms.c and tests/asm/aarch64-linux/forms.c
   are). */
__asm__("# \377\376");

int g, ga[4];
struct S { long a, b, c; } gs;
struct T { char c[3]; };
static void fn(void) {}

void f(struct S *s, struct T *t, int a[3]) {
  long x;
  __asm__("# %0 %1" : "=rm"(*s), "=rm"(*t));
  __asm__("# %0" : "=rm"(*(int (*)[3])a));
  __asm__("# %0 %1 %2" : "=ri"(x), "=mi"(gs.a), "+rmi"(gs.c));
  __asm__ volatile("# \200 %%");
  __asm__ volatile("# \300 %0" : : "r"(x));
#if defined(__x86_64__)
  __asm__ volatile("# %c0 %c1 %c2 %c3 %c4 %c5 %c6" : : "i"(&g), "i"(ga + 2), "i"(&gs.b), "i"("str" + 1),
                   "i"(fn), "i"((long)&g), "i"((void *)16));
  __asm__ volatile("# %* %+ %; %~ %^ %! %=" : : );
  __asm__ volatile("# %0 %1" : : "ai"(3 + 4), "ami"(sizeof(int)) : "eax");
#endif
}
