/* Reaching the } of main returns 0 (C11 5.1.2.2.3), after a call whose
   value, an arm of a discarded conditional, is not used (6.9.1p12; issue
   #241). */
#include <stdio.h>
int f(int x) { if (x) return 1; }
double d(int x) { if (x) return 1; }
int main(void) {
  volatile int t = 1;
  printf("%d\n", f(1));
  t ? f(0) : d(0);
}
