/* expect: conv.incompatible-pointer count 3 */
/* Only pointers to character types are accepted with
   conv.char-pointer-sign (#418): `int *` and `unsigned int *`, and `short
   *` and `unsigned short *`, stay errors, which GCC 14 accepts with
   -Wpointer-sign (rejected with -pedantic-errors). */
unsigned *f(int *p) { return p; }
void g(unsigned short *u, int *i) {
  short *s = u;
  unsigned *v;
  v = i;
  (void)s; (void)v;
}
