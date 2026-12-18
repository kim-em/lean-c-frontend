/* The two results of unseq_union_orders.c, followed by six expressions
   with a union-member-free store and a read of distinct private objects:
   their operands cannot observe each other, so they are not permuted, and
   the exploration finds both results within the default 64 runs. */
union u { unsigned i; unsigned char b[4]; char c; };
union v { int a; long l; };
int main(void) {
  union u g;
  g.i = 0x100;
  int r = (g.c = 5) + (int)(g.i & 0xff);
  union v t = {1};
  int j = 0;
  for (int k = 0; k < 6; k++) (void)((j = 0) + t.a);
  return r + j;
}
