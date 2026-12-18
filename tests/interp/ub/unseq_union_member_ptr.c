/* expect-ub: unsequenced */
/* A known imprecision shared with lean-verified-c-compiler's semantics: a
   byte read through a pointer to a declared byte member is classified by
   the syntax of the lvalue (`*q`), as a representation access, so it
   conflicts with the store to g.i, although C17 would define it
   (docs/INTERP.md, Sequencing). */
union u { unsigned i; unsigned char b[4]; char c; };
int main(void) {
  union u g;
  g.i = 0;
  unsigned char *q = g.b;
  return ((g.i = 2) != 0) + *q;
}
