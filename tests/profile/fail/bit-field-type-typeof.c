/* expect: profile.bit-field-type at 4:16 */
/* An object declared with typeof of a value of a 40-bit type. */
struct S { unsigned long x : 40; } s;
void f(void) { __typeof__ (s.x + 1) y = 0; (void)y; }
