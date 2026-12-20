/* expect: init.not-constant at 6:45 */
/* A static initialiser accepted with conv.char-pointer-sign (#418) is
   still checked as a constant expression (6.7.9p4): `p` is not an address
   constant, in a scalar or in an aggregate. GCC 14 warns
   (-Wpointer-sign) and rejects it. */
void f(char *p) { static unsigned char *q = p; (void)q; }
