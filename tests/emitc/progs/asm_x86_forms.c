/* emitc-target: x86_64-linux. Milestone 13 forms: symbolic immediates (through `&`, and with
   conditions on a defined weak symbol), punctuation operands, register-or-memory outputs of
   aggregates in memory, immediates among an output's places, clobbers that leave an input an
   immediate (an integer or a symbolic one), and template bytes that are not UTF-8. The
   interpreter reports this program as unsupported (tests/interp/run.sh). */
#include <stdio.h>

int g = 42;
int ga[4] = {10, 20, 30, 40};
int gb[4] = {50, 60, 70, 80};
int gw __attribute__((weak)) = 5;
struct S { long a, b, c; } gs = {1, 2, 3};
static int seven(void) { return 7; }
__asm__("# file-scope asm \376\375");

int main(void) {
  /* Symbolic immediates. */
  int *p;
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "i"(&g));
  printf("sym %d", *p);
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "i"(&ga[2]));
  printf(" %d", *p);
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "i"(ga + 3));
  printf(" %d", *p);
  long *lp;
  __asm__("lea %c1(%%rip), %0" : "=r"(lp) : "i"(&gs.b));
  printf(" %ld", *lp);
  const char *s;
  __asm__("lea %c1(%%rip), %0" : "=r"(s) : "i"("hello" + 1));
  printf(" %s", s);
  int (*fp)(void);
  __asm__("lea %c1(%%rip), %0" : "=r"(fp) : "i"(seven));
  printf(" %d", fp());
  __asm__("lea %c1(%%rip), %0" : "=r"(lp) : "i"((long)&gs));
  printf(" %ld", *lp);
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "i"((char *)&ga[1] + 4));
  printf(" %d", *p);
  void *v;
  __asm__("mov %1, %0" : "=r"(v) : "i"((void *)8));
  printf(" %ld", (long)v);
  /* A floating condition under `&`, and one on a defined weak symbol. */
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "i"(&(1.0 + 2.0 ? ga : gb)[1]));
  printf(" %d", *p);
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "i"(&gw ? &gb[2] : &g));
  printf(" %d\n", *p);

  /* Punctuation operands. */
  int x = 0;
  __asm__("movl $5, %0 %; %+ %^ %! # %~" : "=r"(x));
  printf("punct %d", x);
  __asm__("lea 1f(%%rip), %%rax\n\tjmp %*%%rax\n\tmovl $9, %0\n1:\tmovl $6, %0" : "=r"(x) : : "rax");
  printf(" %d\n", x);

  /* Register-or-memory outputs of other types. */
  struct S st = {1, 2, 3};
  __asm__("movq $11, %0\n\tmovq $12, 8+%0\n\tmovq $13, 16+%0" : "=rm"(st));
  printf("mem %ld %ld %ld", st.a, st.b, st.c);
  int arr[3];
  __asm__("movl $21, %0\n\tmovl $22, 4+%0\n\tmovl $23, 8+%0" : "=rm"(arr));
  printf(" %d %d %d\n", arr[0], arr[1], arr[2]);

  /* Immediates among an output's places. */
  long r;
  __asm__("movq $31, %0" : "=ri"(r));
  printf("imm %ld", r);
  __asm__("movq $32, %0" : "=mi"(r));
  printf(" %ld", r);
  __asm__("movq $33, %0" : "=rmi"(r));
  printf(" %ld\n", r);

  /* Clobbers leaving other places. */
  int y = 0;
  printf("clob");
  __asm__("movl %1, %0" : "=r"(y) : "ai"(42) : "eax");
  printf(" %d", y);
  __asm__("movl %1, %0" : "=r"(y) : "ami"(40 + 3) : "eax");
  printf(" %d", y);
  /* A symbolic immediate where the clobbers take the register. */
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "ai"(&g) : "eax");
  printf(" %d", *p);
  __asm__("lea %c1(%%rip), %0" : "=r"(p) : "ai"(gb) : "eax");
  printf(" %d\n", *p);

  /* Template bytes that are not UTF-8. */
  const unsigned char *b;
  __asm__(".pushsection .rodata\n1:\t.ascii \"\377\303(\"\n\t.popsection\n\tlea 1b(%%rip), %0 # \200" : "=r"(b));
  __asm__("# basic asm \200 %0");
  printf("bytes %d %d %d\n", b[0], b[1], b[2]);
  return 0;
}
