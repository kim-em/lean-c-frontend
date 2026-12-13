/* GNU asm statements (milestone 13), on either target: basic and extended
   asm, file-scope asm, outputs (= and +, early clobber), inputs (registers,
   memory, immediates, matching constraints), named operands and operand
   modifiers, clobbers, volatile, asm in a statement expression, and an asm
   label on declarations. Not run (tests/emitc/progs/asm_x86.c and
   tests/aarch64/asm are). */
__asm__(".pushsection .note.lcf, \"a\"\n\t.long 0\n\t.popsection");
__asm__("" "");

extern int renamed __asm__("lcf_renamed_object");
int answer(void) __asm__("lcf_answer");

struct S { int a : 5; int b; long c[2]; };
enum { K = 4 };

int f(int x, const long *p, struct S *s) {
  int y, z = 1;
  __asm__("" : "=r"(y) : "r"(x));
  __asm__ volatile("" : "=r"(z) : "0"(x), "i"(K * 2), "n"(-1) : "memory", "cc");
  __asm__("" : [out] "=&r"(y) : [in] "rm"(x), "m"(*p), "m"(s->c));
  __asm__("" : "+m"(s->b), "=r"(s->a));
#if defined(__x86_64__)
#define COMMENT "#"
#else
#define COMMENT "//"
#endif
  __asm__ __volatile__(COMMENT " %% %= %[in]" : : [in] "r"(__extension__ ({ int t = x; t * 2; })));
  asm("");
  __asm__ inline("" : "=r"(y));
  double d = 1.0;
#if defined(__x86_64__)
  unsigned lo, hi;
  __asm__("" : "=a"(lo), "=d"(hi) : "c"(x), "S"(p), "D"(s) : "rbx", "r12", "xmm1", "st", "flags");
  __asm__("" : "+x"(d) : "q"((char)x) : "%rax");
#elif defined(__aarch64__)
  __asm__("mov %w0, %w1" : "=r"(y) : "r"(x) : "x0", "w1", "v2", "d3");
  __asm__("" : "+x"(d) : : "q4", "x30");
#endif
  return x + y + z + (int)d + renamed + answer();
}
