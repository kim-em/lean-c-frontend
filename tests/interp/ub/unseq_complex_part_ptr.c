/* expect-ub: unsequenced */
/* A store to the real part of `z` through a pointer, unsequenced with a
   read of `z`: a part is an element of the complex object (C17 6.2.5p13),
   so the same object. The interpreter recognises the part from the bytes'
   effective type; lean-verified-c-compiler's semantics at ddef91282 does
   so only from the lvalue's syntax (`isPartLv`; docs/INTERP.md, Stricter
   than the compiler). */
int main(void) {
  double _Complex z = 1.0;
  double *p = &__real__ z;
  double _Complex w = z + (*p = 3.0);
  return (int)__real__ w;
}
