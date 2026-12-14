/* Milestone 13 forms on AArch64: register-or-memory outputs of aggregates
   in memory, immediates among an output's places, clobbers that leave an
   input an immediate, and template bytes that are not UTF-8 (AArch64 has no
   symbolic immediates or punctuation operands: fail/). */
#include <stdio.h>

__asm__("// file-scope asm \376\375");

struct S { long a, b, c; };

int main(void) {
  struct S st;
  __asm__("stp %1, %2, %0" : "=rm"(st) : "r"(11L), "r"(12L));
  printf("mem %ld %ld", st.a, st.b);
  char arr[5];
  __asm__("str %w1, %0" : "=rm"(arr) : "r"(0x34333231));
  printf(" %c%c%c%c\n", arr[0], arr[1], arr[2], arr[3]);

  long r;
  __asm__("mov %0, #31" : "=ri"(r));
  printf("imm %ld", r);
  __asm__("mov %0, #33" : "=rmi"(r));
  printf(" %ld\n", r);

  __asm__ volatile("// %0" : : "ri"(40 + 2)
                   : "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13",
                     "x14", "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26",
                     "x27", "x28", "x30");

  const unsigned char *b;
  __asm__(".pushsection .rodata\n1:\t.ascii \"\377\303(\"\n\t.popsection\n\tadr %0, 1b // \200" : "=r"(b));
  __asm__("// basic asm \200 %0");
  printf("bytes %d %d %d\n", b[0], b[1], b[2]);
  return 0;
}
