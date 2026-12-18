/* expect-ub: dead-object */
/* A pointer member of a structure copied whole is fine, but reading it is not. */
struct S { int *p; int v; };
int main(void) {
  struct S a, b;
  { int x = 1; a.p = &x; }
  a.v = 2;
  b = a;
  return b.p != 0;
}
