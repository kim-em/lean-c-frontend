/* expect: profile.bit-field-type */
/* An object declared with __auto_type from a value of a 40-bit type. */
struct S { long x : 40; } s;
long f(void) { __auto_type y = s.x + 1; return y; }
