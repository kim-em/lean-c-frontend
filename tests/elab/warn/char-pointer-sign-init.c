/* expect: conv.char-pointer-sign */
/* gcc: pointer targets in initialization of 'unsigned char \*' from 'char \*' differ in signedness */
/* Initialisers (#418): of a scalar, of a member of a structure and an
   element of an array (aggregate subobjects, with and without braces and
   designators), of a compound literal, and of objects with static storage,
   whose initialisers are still address constants (6.6p9: `buf`, `buf + 1`
   and `&buf[2]` are). */
struct S { int n; unsigned char *p; signed char *q[2]; };
static char buf[8];
static unsigned char *sp = buf;
static struct S ss = { 1, buf + 1, { &buf[2], buf } };
static struct S sd = { .q[1] = buf, .p = buf };
void f(char *c) {
  unsigned char *u = c;
  struct S s = { 2, c, { c } };
  struct S t = { .q = { [1] = c }, .p = c };
  unsigned char *v = { c };
  static unsigned char *w = buf;
  unsigned char *x = (unsigned char *){ c };
  (void)u; (void)s; (void)t; (void)v; (void)w; (void)x;
}
