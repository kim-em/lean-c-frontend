/* expect-ub: unsequenced */
/* Bit-fields of a union with the same first bit and width are the same
   scalar object for the rule (bfTouch compares ranges). */
union u { struct { unsigned a : 3; } x; struct { unsigned b : 3; } y; };
int main(void) {
  union u g;
  g.x.a = 0;
  return (g.x.a = 1) + g.y.b;
}
