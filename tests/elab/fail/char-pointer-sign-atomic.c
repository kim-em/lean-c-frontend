/* expect: conv.incompatible-pointer count 2 */
/* A pointer to an atomic character type converts to no pointer to another
   character type (#418), as in GCC 14. */
unsigned char *f(_Atomic char *p) { return p; }
void g(char *p) { _Atomic unsigned char *q = p; (void)q; }
