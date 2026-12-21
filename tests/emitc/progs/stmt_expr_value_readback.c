/* --emit=c of statement expressions whose output must read back as the
   same (#447 review): without a value, a last expression statement of a
   type other than `void` before trailing null statements, labelled or
   not, is printed in a block (else it reads back as the value); with a
   value, after null statements only, the value keeps a typedef that
   keeps it from reading back as an lvalue, whose name no identifier of
   the program has. */
#include <stdio.h>
int ticks;
int f(void) { return ++ticks; }
int main(void) {
  int x = 3, __lcf_rvalue = 4;
  (void)({ f(); static int s; ; });
  (void)({ L: f(); static int s2; });
  int a = sizeof ({ f(); static int s3; ; });
  int b = ({ ; struct Q; x; }) - 3;
  int c = ({ struct R; __lcf_rvalue; }) - 4;
  int d = ({ ; ; x; });
  printf("%d %d %d %d %d\n", ticks, a, b, c, d);
  return 0;
}
