/* The x86-64 constraint `N`, an unsigned 8-bit immediate, as musl's
   <bits/io.h> uses it for port numbers ("Nd"): an integer constant from 0
   to 255 (as a signed value of the operand's type) is an immediate, any
   other operand is in the other places. Each asm reports, through `%1`,
   whether the operand is an immediate (`$`) or a register (`%`). */
#include <stdio.h>


static int imm_value(void) {
  int r;
  __asm__("movl %1, %0" : "=r"(r) : "N"(200));
  return r;
}

static int either(unsigned short port) {
  int r;
  /* A variable: in %dx. */
  __asm__("movzwl %w1, %0" : "=r"(r) : "Nd"(port));
  return r;
}

static int big_constant(void) {
  int r;
  /* 1000 is not an unsigned 8-bit immediate: in %edx. */
  __asm__("movl %1, %0" : "=r"(r) : "Nd"(1000));
  return r;
}

static int small_constant(void) {
  int r;
  __asm__("movl %1, %0" : "=r"(r) : "Nd"(0x80));
  return r;
}

static int wide_type(void) {
  int r;
  /* (unsigned short)255 is 255 in its type's width: an immediate. */
  __asm__("movl %1, %0" : "=r"(r) : "N"((unsigned short)255));
  return r;
}

static int or_register(void) {
  int r;
  /* 300 is not, so "Nr" uses a register; 30 is, so "rN" an immediate. */
  __asm__("movl %1, %0\n\taddl %2, %0" : "=&r"(r) : "Nr"(300), "rN"(30));
  return r;
}

int main(void) {
  printf("%d %d %d %d %d %d\n", imm_value(), either(0x3f8), big_constant(), small_constant(),
         wide_type(), or_register());
  return 0;
}
