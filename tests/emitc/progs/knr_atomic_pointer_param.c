/* Old-style definitions with _Atomic pointer parameters (#208): the calls,
   made without a prototype, pass the pointers as they are; --emit=c
   declares the functions with prototypes, and the calls must convert to
   the parameters' value types, not to the atomic types (a cast to which
   is one to the non-atomic type), so that the output elaborates to the
   same calls. */
#include <stdio.h>
int g();
int g(a) int *_Atomic a; { return *a; }
int h(a, b) const char *_Atomic a; short b; { return a[0] + b; }
int k(f) int (*_Atomic f)(void); { return f(); }
int seven(void) { return 7; }
int early(void) { int y = 3; return g(&y); }
int main(void) {
  int x = 4;
  const char *s = "A";
  printf("%d %d %d %d\n", g(&x), h(s, 1), k(seven), early());
  return 0;
}
