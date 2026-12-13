/* More GNU asm on x86-64: bit scans, byte swaps, a locked exchange-and-add
   and a compare-exchange on memory operands, string stores with the fixed
   registers, `%=` labels in an inline function used twice, and a function
   written entirely in file-scope asm. */
#include <stdio.h>

__asm__(".text\n\t.globl asm_add3\n\t.type asm_add3, @function\n"
        "asm_add3:\n\tleal (%rdi,%rsi), %eax\n\taddl %edx, %eax\n\tret\n\t.size asm_add3, .-asm_add3");
int asm_add3(int, int, int);

static inline int highest_bit(unsigned v) {
  int r;
  __asm__("bsrl %1, %0\n\tjnz 1%=f\n\tmovl $-1, %0\n1%=:" : "=&r"(r) : "rm"(v) : "cc");
  return r;
}

static int fetch_add(int *p, int v) {
  __asm__ volatile("lock xaddl %0, %1" : "+r"(v), "+m"(*p) : : "memory", "cc");
  return v;
}

static int cas(int *p, int expected, int desired) {
  int prev;
  __asm__ volatile("lock cmpxchgl %2, %1" : "=a"(prev), "+m"(*p) : "r"(desired), "0"(expected) : "memory", "cc");
  return prev;
}

int main(void) {
  unsigned w = 0x12345678u;
  __asm__("bswapl %0" : "+r"(w));
  int shared = 10;
  int old = fetch_add(&shared, 5);
  int c1 = cas(&shared, 15, 99), c2 = cas(&shared, 15, 7);
  char buf[8];
  void *dst = buf;
  unsigned long n = sizeof buf - 1;
  __asm__ volatile("rep stosb" : "+D"(dst), "+c"(n) : "a"('z') : "memory");
  buf[7] = 0;
  unsigned short h = 0xabcd;
  __asm__("rolw $8, %0" : "+r"(h) : : "cc");
  printf("%d %d %d %x %d %d %d %d %s %x %d\n", highest_bit(0), highest_bit(1), highest_bit(0x80000000u),
         w, old, c1, c2, shared, buf, h, asm_add3(1, 2, 3));
  return 0;
}
