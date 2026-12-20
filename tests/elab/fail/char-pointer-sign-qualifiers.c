/* expect: conv.incompatible-pointer count 4 */
/* Pointers to character types of different signedness whose pointees'
   qualifiers differ stay errors (#418): adding `const` or `volatile`, or
   dropping them. GCC 14 warns about the first two (-Wpointer-sign) and
   the last two (-Wdiscarded-qualifiers); -pedantic-errors rejects them. */
const unsigned char *f(char *p) { return p; }
void g(char *p, const char *cp, volatile signed char *vp) {
  volatile unsigned char *a = p;
  unsigned char *b;
  b = cp;
  char *c = vp;
  (void)a; (void)b; (void)c;
}
