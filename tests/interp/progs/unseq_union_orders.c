/* A store to one member of a union and an unsequenced read of an
   overlapping member of another layout are defined (C17 6.5p2: distinct
   objects), and their order shows in the result. The interpreter explores
   both orders of an operand list that touches a member of a union or a
   bit-field and has an effect (docs/INTERP.md, Unspecified orders), and
   reports both results. */
union u { unsigned i; unsigned char b[4]; char c; };
int main(void) {
  union u g;
  g.i = 0x100;
  /* The read of g.i sees 0x100 before the store to g.c, 0x105 after. */
  return (g.c = 5) + (int)(g.i & 0xff);
}
