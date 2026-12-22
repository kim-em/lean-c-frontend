/* expect: init.array at 7:23 */
/* The same for an array member, rather than brace elision into its first
   element, which would store the literal's address there (#342). */
struct I { void *p; volatile int x; };
struct H { struct I a[2]; int z; };
int f(void) {
  struct H h = { .a = (struct I[2]){{0, 1}, {0, 2}} };
  return h.a[1].x;
}
