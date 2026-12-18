/* expect-ub: unsequenced */
/* The same byte member, stored and read unsequenced. */
union u { unsigned i; char c; };
int main(void) {
  union u g;
  g.i = 0;
  return (g.c = 1) + g.c;
}
