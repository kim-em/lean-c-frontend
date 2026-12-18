/* Overlapping members of a union of different sizes, neither of one byte,
   and a bit-field with an overlapping scalar member, are distinct objects
   for the rule (Touch.Same; the bit-field's touch is of its bits,
   lean-verified-c-compiler PR #217), so these are defined. Each store
   writes the value already there. */
#include <stdio.h>
union w { int i; short s[2]; };
union bf { unsigned i; struct { unsigned a : 3, b : 5; } f; };
int main(void) {
  union w h;
  h.i = 7;
  int r1 = (h.i = 7) + h.s[0];
  union bf k;
  k.i = 0;
  k.f.a = 1;
  int r2 = ((k.i = 1) != 0) + k.f.a;
  int r3 = (k.f.a = 1) + (int)k.i;
  printf("%d %d %d\n", r1, r2, r3);
  return 0;
}
