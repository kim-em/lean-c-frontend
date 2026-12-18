/* expect-ub: unsequenced */
/* Members of the same size at the same offset occupy the same region of
   storage, and are one scalar object for the rule (Touch.Same). */
union u { int i; unsigned v; };
int main(void) {
  union u g;
  g.i = 0;
  return (g.i = 1) + (int)g.v;
}
