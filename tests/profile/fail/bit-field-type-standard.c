/* expect: profile.bit-field-type */
/* A bit-field value whose type in GCC is a standard type narrower than the
   declared one: unsigned char for an unsigned int of width 8. */
struct S { unsigned f : 8; } s;
int f(void) { return sizeof (s.f = 1); }
