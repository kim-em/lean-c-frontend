/* Bit-fields of an uninitialised structure written one at a time; each read
   is of a field that was written. */
#include <stdio.h>
struct S { unsigned a : 3, b : 3, c : 7; int d : 5; };
int main(void) {
  struct S s;
  s.b = 5;
  s.c = 100;
  s.a = 2;
  s.d = -3;
  printf("%u %u %u %d\n", s.a, s.b, s.c, s.d);
  struct S t = s;
  printf("%u %d\n", t.c, t.d);
  return 0;
}
