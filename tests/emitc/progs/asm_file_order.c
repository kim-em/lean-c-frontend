/* emitc-target: x86_64-linux. File-scope asm among the objects: GCC (at
   -O0) outputs the objects, the function definitions and the file-scope
   asm in source order, an object at its first definition, tentative or
   not, or its first declaration when that is thread-local or has a
   section, a function at its definition or an earlier declaration with a
   section, and a block-scope static at the end. An asm runs in the section
   the output before it leaves, so it can measure where the objects are:
   --emit=c must keep the order (docs/AST.md, *--emit=c*), and print the
   constants GCC does not output among the objects as GCC's own. The interpreter
   reports these programs as unsupported (tests/interp/run.sh). */
#include <stdio.h>

#define SEC(s) __attribute__((section(s), aligned(4)))

/* An asm right after an object in a custom section, which checks its
   offset from the object when it is assembled. */
SEC("lcf_a") int obj = 42;
__asm__(".section lcf_a,\"aw\"\n\t.if . - obj != 4\n\t.error \"not after obj\"\n\t.endif\n"
        "\t.globl off_a\noff_a:\t.long . - obj\n\t.previous");

/* A tentative definition, then the definition: output at the first. */
SEC("lcf_t") int tent;
__asm__(".section lcf_t,\"aw\"\n\t.globl off_tn\noff_tn:\t.long . - tent\n\t.previous");
SEC("lcf_t") int tent = 7;

/* Declarations, then the definition after an asm: without a section the
   object is output at its definition, with one at the declaration. */
extern int late_plain;
extern SEC("lcf_e") int late;
__asm__(".section lcf_e,\"aw\"\n\t.balign 4\n\t.globl mark_e\nmark_e:\n\t.previous");
SEC("lcf_e") int late = 9;
__attribute__((section("lcf_p"), aligned(4))) int late_plain = 10;
__asm__(".section lcf_e,\"aw\"\n\t.globl off_e\noff_e:\t.long late - mark_e\n\t.previous");
__asm__(".section lcf_p,\"aw\"\n\t.globl off_p\noff_p:\t.long . - late_plain\n\t.previous");

/* A block-scope static is output at the end, not between b1 and b2. */
SEC("lcf_b") int b1 = 1;
static int bump(void) {
  static SEC("lcf_b") int calls;
  static const char *const tag = "bump";
  return ++calls + (tag[0] == 'b');
}
SEC("lcf_b") int b2 = 3;
__asm__(".section lcf_b,\"aw\"\n\t.globl off_b\noff_b:\t.long b2 - b1\n\t.previous");

/* An internal object, tentative first; one used by a function only. */
SEC("lcf_s") static int st;
__asm__(".section lcf_s,\"aw\"\n\t.globl off_s\noff_s:\t.long . - st\n\t.previous");
SEC("lcf_s") static int st = 11;

/* A thread-local object is output at its first declaration. */
extern _Thread_local int tl;
__asm__(".section .tdata,\"awT\",@progbits\n\t.balign 4\n.Lmark_tl:\t.long 5\n\t.previous\n"
        "\t.data\n\t.globl off_tl\noff_tl:\t.long .Lmark_tl - tl\n\t.previous");
_Thread_local int tl = 6;

/* A function with a section, declared before the asm and defined after
   it: output at the declaration. */
__attribute__((section("lcf_x"))) int early_fn(void);
__asm__(".section lcf_x,\"ax\"\nmark_x:\n\t.previous\n"
        "\t.data\n\t.globl off_x\noff_x:\t.quad mark_x - early_fn\n\t.previous");
int early_fn(void) { return 3; }

/* A compound literal is output before the object it initialises, a string
   literal before the first definition that uses it. */
SEC("lcf_c") int *lit = (int[]){4, 5};
__asm__(".section lcf_c,\"aw\"\n\t.globl off_c\noff_c:\t.long . - lit\n\t.previous");
SEC("lcf_c") const char *str = "str";

/* The constants a function uses (a string literal, the source of an
   array's initialisation) are not output among the objects. */
int d1 = 1;
static int greet(char *out) {
  char buf[16] = "hi";
  return sprintf(out, "%s %s", buf, "there");
}
int d2 = 2;
__asm__("\t.data\n\t.globl off_d\noff_d:\t.long d2 - d1\n\t.previous");

extern int off_a, off_tn, off_e, off_p, off_b, off_s, off_tl, off_c, off_d;
extern long off_x;

int main(void) {
  bump();
  printf("%d %d %d %d %d %d %d %d %d %s\n", obj, tent, late, late_plain, b1 + b2, st + bump(), tl,
         early_fn(), lit[1], str);
  printf("%d %d %d %d %d %d %d %d\n", off_a, off_tn, off_e, off_p, off_b, off_s, off_tl, off_c);
  char g[16];
  greet(g);
  printf("%d %d %d %s\n", off_x > 0, off_d, d1 + d2, g);
  return 0;
}
