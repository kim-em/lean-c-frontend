/* GNU asm statements on AArch64 (milestone 13): basic and extended asm,
   file-scope asm, outputs (= and +, early clobber), inputs (general and
   SIMD registers, memory, immediates, matching constraints), named
   operands and operand modifiers, clobbers and volatile. */
#include <stdio.h>
#include <string.h>

__asm__(".globl asm_answer\n\t.type asm_answer, %function\nasm_answer:\n\tmov w0, #42\n\tret\n\t.size asm_answer, .-asm_answer");
__asm__(".section .rodata\n\t.globl asm_table\n\t.balign 4\nasm_table:\n\t.word 3, 1, 4, 1, 5\n\t.text");

int asm_answer(void);
extern const int asm_table[5];

struct S { int a : 5; int b; long c[2]; };
enum { SHIFT = 3 };
long counter;

static unsigned long add_carry(unsigned long a, unsigned long b, unsigned long *carry) {
  unsigned long c;
  __asm__("adds %[a], %[a], %[b]\n\tcset %[c], cs" : [a] "+r"(a), [c] "=&r"(c) : [b] "r"(b) : "cc");
  *carry = c;
  return a;
}

static long sum_loop(const long *p, int n) {
  long s = 0;
  for (int i = 0; i < n; i++) {
    long t;
    __asm__("ldr %1, %2\n\tadd %0, %0, %1" : "+r"(s), "=&r"(t) : "m"(p[i]));
  }
  return s;
}

int main(void) {
  int x = 5, y;
  __asm__("add %w0, %w1, #1" : "=r"(y) : "r"(x));
  long z = 7;
  __asm__ __volatile__("add %[v], %[v], %[inc]" : [v] "+r"(z) : [inc] "i"(3 * 2));
  struct S s = {1, 2, {10, 20}};
  __asm__("ldr %w1, %0\n\tadd %w1, %w1, #1\n\tstr %w1, %0" : "+m"(s.b), "=&r"(y));
  int w;
  __asm__("add %w0, %w0, #10" : "=r"(w) : "0"(x));
  double d = 2.5, e;
  __asm__("fadd %d0, %d1, %d1" : "=x"(e) : "x"(d));
  __asm__("" ::: "memory");
  asm("nop");
  __asm volatile("nop; nop");
  unsigned long carry;
  unsigned long r = add_carry(~0ul, 2, &carry);
  long arr[4] = {1, 2, 3, 4};
  long total = sum_loop(arr, 4);
  long big;
  __asm__("lsl %0, %1, %2" : "=&r"(big) : "r"((long)x), "n"(SHIFT));
  long saved;
  __asm__("mov x19, %1\n\tmov %0, x19" : "=r"(saved) : "r"(z) : "x19");
  __asm__("ldr x9, %0\n\tadd x9, x9, #1\n\tstr x9, %0" : "+m"(counter) : : "x9");
  __asm__("ldr x9, %0\n\tadd x9, x9, #1\n\tstr x9, %0" : "+m"(counter) : : "x9");
  int lbl;
  __asm__("b 1f\n1:\tmov %w0, #%1" : "=r"(lbl) : "i"(77));
  long fromstmt;
  __asm__("mov %0, %1" : "=r"(fromstmt) : "r"(({ long t = 100; t + x; })));
  printf("%d %ld %d %d %g %d %d\n", y, z, s.b, w, e, asm_answer(), asm_table[2]);
  printf("%lu %lu %ld %ld %ld %ld %d %ld\n", r, carry, total, big, saved, counter, lbl, fromstmt);
  return s.b != 3;
}
