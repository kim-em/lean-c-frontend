/* expect-ub: unsequenced */
/* A byte read through a pointer into the representation of g.i, unsequenced
   with a store to g.i: a representation access (Touch.repr) to a byte of
   the scalar stored, so the same scalar object (C17 6.5p2, 6.5p7). */
union u { unsigned i; unsigned char b[4]; char c; };
int main(void) {
  union u g;
  g.i = 0;
  return ((g.i = 2) != 0) + *((unsigned char *)&g.i + 1);
}
