/* expect: expr.pointer-diff */
/* The difference of pointers to character types of different signedness
   stays an error (#418), as in GCC 14. */
long f(char *p, unsigned char *q) { return p - q; }
