/* expect: conv.char-pointer-sign */
/* gcc: pointer targets in returning 'char \*' from a function with return type 'unsigned char \*' differ in signedness */
/* A `char *` returned from a function that returns `unsigned char *`
   (#418), and a `const char *` from one returning `const signed char *`:
   the same qualifiers, so accepted with the warning. */
static char buf[4];
unsigned char *f(void) { return buf; }
const signed char *g(const char *p) { return p; }
