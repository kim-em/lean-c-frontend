/* Calls of functions that reach their closing } are defined when their
   values are not used (C11 6.9.1p12; issue #241): in discarded expression
   statements, as left operands of a comma, in the clauses of a for, and
   as the arms of a discarded conditional, where an arm is converted to
   the result's type (6.5.15p5) but the result is not used. Each call is
   made (it prints), and only the selected arm of a conditional. */
#include <stdio.h>
int f(int x) { printf("f%d\n", x); if (x) return 1; }
long g(int x) { printf("g%d\n", x); if (x) return 1; }
float h(int x) { printf("h%d\n", x); if (x) return 1; }
_Bool b(int x) { printf("b%d\n", x); if (x) return 1; }
int main(void) {
  volatile int t = 1, u = 0;
  f(0);
  t ? f(0) : g(1);
  u ? f(1) : g(0);
  t ? h(0) : 2.0;
  t ? b(0) : 1;
  (t ? f(0) : g(1)), printf("%d\n", f(1));
  for (f(0); t; t ? g(0) : f(1)) t = 0;
  return 3;
}
