/* expect-ub: unsequenced */
/* On its second evaluation, the compound literal's zeroing of `s` (its
   omitted member, a structure holding bit-fields) is unsequenced with the
   read of the bit-field `p->s.f` through a pointer to the first instance
   of the same literal: the same scalar object. The interpreter's zeroing
   touches bits as well as bytes, so it sees the bit-field; lean-verified-
   c-compiler's semantics at ddef91282 does not (`litZeroAgg`'s
   `byteWrites`; docs/INTERP.md, Stricter than the compiler). */
struct S { unsigned f : 3, g : 5; };
struct T { int x; struct S s; };
static struct T *p;
static int f(struct T *q, unsigned v) { p = q; return (int)v; }
int main(void) {
  int r = 0, k = 0;
again:
  r += f(&(struct T){.x = 2}, k ? p->s.f : 0);
  if (k++ == 0) { p->s.f = 3; goto again; }
  return r;
}
