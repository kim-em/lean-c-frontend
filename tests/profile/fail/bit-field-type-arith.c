/* expect: profile.bit-field-type */
/* sizeof of arithmetic on a bit-field wider than int, done in GCC's 40-bit
   type. */
struct S { unsigned long x : 40; } s;
int f(void) { return sizeof (s.x + 1); }
