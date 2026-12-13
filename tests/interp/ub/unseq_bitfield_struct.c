/* expect-ub: unsequenced */
/* A bit-field is modified unsequenced with a read of the structure that
   holds it. */
struct S { unsigned a : 3, b : 3; };
int main(void) {
  struct S s = {1, 2}, t;
  int r = (t = s, 0) + s.b++;
  return r + t.a;
}
