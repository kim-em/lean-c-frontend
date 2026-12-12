/* Recursion and mutual recursion. */
#include <stdio.h>
static int is_odd(unsigned n);
static int is_even(unsigned n) { return n == 0 ? 1 : is_odd(n - 1); }
static int is_odd(unsigned n) { return n == 0 ? 0 : is_even(n - 1); }
long fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int ack(int m, int n) { return m == 0 ? n + 1 : n == 0 ? ack(m - 1, 1) : ack(m - 1, ack(m, n - 1)); }
void hanoi(int n, char a, char b, char c, int *moves) {
  if (n == 0) return;
  hanoi(n - 1, a, c, b, moves);
  ++*moves;
  hanoi(n - 1, c, b, a, moves);
}
int main(void) {
  int moves = 0;
  hanoi(10, 'a', 'b', 'c', &moves);
  printf("%ld %d %d %d %d\n", fib(20), ack(2, 3), is_even(10), is_odd(7), moves);
  return (int)(fib(10) % 256);
}
