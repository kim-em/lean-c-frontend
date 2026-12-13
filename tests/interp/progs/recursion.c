/* Recursion, including a moderately deep one. */
#include <stdio.h>
static long depth(int n) { return n == 0 ? 0 : 1 + depth(n - 1); }
static int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
static int ack(int m, int n) { return m == 0 ? n + 1 : n == 0 ? ack(m - 1, 1) : ack(m - 1, ack(m, n - 1)); }
static int even(int n);
static int odd(int n) { return n == 0 ? 0 : even(n - 1); }
static int even(int n) { return n == 0 ? 1 : odd(n - 1); }
int main(void) {
  printf("%ld %d %d %d %d\n", depth(10000), fib(15), ack(2, 3), even(101), odd(101));
  return 0;
}
