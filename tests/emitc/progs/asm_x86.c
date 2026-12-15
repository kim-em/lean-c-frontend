/* emitc-target: x86_64-linux. GNU asm statements on x86-64 (milestone 13): basic and extended asm,
   file-scope asm, outputs (= and +, early clobber), inputs (registers, the
   fixed-register classes, memory, immediates, matching constraints), named
   operands and operand modifiers, clobbers and volatile. The interpreter
   reports these programs as unsupported (tests/interp/run.sh). */
#include <stdio.h>
#include <string.h>

__asm__(".globl asm_answer\n\t.type asm_answer, @function\nasm_answer:\n\tmovl $42, %eax\n\tret\n\t.size asm_answer, .-asm_answer");
__asm__(".section .rodata\n\t.globl asm_table\nasm_table:\n\t.long 3, 1, 4, 1, 5\n\t.text");

int asm_answer(void);
extern const int asm_table[5];

struct S { int a : 5; int b; long c[2]; };
enum { SHIFT = 3 };
long counter;

static unsigned add_carry(unsigned a, unsigned b, unsigned *carry) {
  unsigned char c;
  __asm__("addl %[b], %[a]\n\tsetc %[c]" : [a] "+r"(a), [c] "=q"(c) : [b] "rm"(b) : "cc");
  *carry = c;
  return a;
}

static void copy_bytes(void *dst, const void *src, unsigned long n) {
  __asm__ volatile("rep movsb" : "+D"(dst), "+S"(src), "+c"(n) : : "memory");
}

static long sum_loop(const long *p, int n) {
  long s = 0;
  for (int i = 0; i < n; i++)
    __asm__("addq %1, %0" : "+r"(s) : "m"(p[i]));
  return s;
}

int main(void) {
  int x = 5, y;
  __asm__("movl %1, %0\n\taddl $1, %0" : "=r"(y) : "r"(x));
  long z = 7;
  __asm__ __volatile__("addq %[inc], %[v]" : [v] "+r"(z) : [inc] "i"(3 * 2) : "cc");
  unsigned lo, hi;
  __asm__("movl $1, %%eax\n\tmovl $2, %%edx" : "=a"(lo), "=d"(hi) : : "memory");
  struct S s = {1, 2, {10, 20}};
  __asm__("incl %0" : "+m"(s.b));
  int w;
  __asm__("leal 10(%1), %0" : "=r"(w) : "0"(x));
  double d = 2.5, e;
  __asm__("addsd %1, %0" : "=x"(e) : "x"(d), "0"(d));
  __asm__("" ::: "memory");
  /* Clobbers written with '%' keep it through the round trip (#70). */
  __asm__ __volatile__("" : : : "%memory", "cc", "%cc", "%rax");
  asm("nop");
  __asm volatile("nop; nop");
  unsigned carry;
  unsigned r = add_carry(0xffffffffu, 2, &carry);
  char buf[16] = {0};
  copy_bytes(buf, "inline asm", 11);
  long arr[4] = {1, 2, 3, 4};
  long total = sum_loop(arr, 4);
  short sh = 0x1234;
  __asm__("xchgb %b0, %h0" : "+a"(sh));
  long big;
  __asm__("movq %1, %q0\n\tshlq %2, %q0" : "=&r"(big) : "r"((long)x), "n"(SHIFT));
  int bx;
  __asm__("movl %1, %%ebx\n\tmovl %%ebx, %0" : "=r"(bx) : "rm"(x) : "rbx");
  __asm__("addq $1, %0" : "+m"(counter));
  __asm__("addq $1, %0" : "+m"(counter));
  int lbl;
  __asm__("jmp 1f\n1:\tmovl $%c1, %0" : "=r"(lbl) : "i"(77));
  long fromstmt;
  __asm__("movq %1, %0" : "=r"(fromstmt) : "r"(({ long t = 100; t + x; })));
  printf("%d %ld %u %u %d %d %g %d %d\n", y, z, lo, hi, s.b, w, e, asm_answer(), asm_table[2]);
  printf("%u %u %s %ld %x %ld %d %ld %d %ld\n", r, carry, buf, total, (unsigned short)sh, big, bx,
         counter, lbl, fromstmt);
  return strcmp(buf, "inline asm") != 0;
}
