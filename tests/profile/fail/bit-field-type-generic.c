/* expect: profile.bit-field-type -std=c11 */
/* _Generic on a bit-field value: GCC selects by its 5-bit type, so not the
   association for int. */
struct S { int f : 5; } s;
int f(void) { return _Generic(s.f, int: 1, default: 0); }
