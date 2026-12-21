/* A static function named like a builtin beside one named as --emit=c
   would rename it (#477, Codex review): the output picks a free name, and
   keeps the symbol with an __asm__ label. A static function named like a
   builtin whose block-scope static holds a label's address keeps that
   object in its body. A lifted static named __builtin_1 keeps its name
   in the normalised listing. */
#include <stdio.h>
static int __builtin_popcount(unsigned x) { return (int)x + 100; }
static int __lcf__builtin_popcount(unsigned x) { return (int)x + 200; }
static int __builtin_ctz(unsigned x) {
  static void *table[] = { &&one, &&two };
  goto *table[x & 1];
one:
  return 10;
two:
  return 20;
}
static int counter(void) { static int __builtin_1; return ++__builtin_1; }
int main(void) {
  counter();
  printf("%d %d %d %d %d\n", __builtin_popcount(1), __lcf__builtin_popcount(1),
         __builtin_ctz(0), __builtin_ctz(1), counter());
  return 0;
}
