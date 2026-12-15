/* expect: profile.bit-field-type */
/* __alignof__ of a bit-field value of a 40-bit type. */
struct S { unsigned long x : 40; } s;
int f(void) { return __alignof__ ((0, s.x)); }
