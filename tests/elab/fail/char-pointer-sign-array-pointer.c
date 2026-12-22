/* expect: conv.incompatible-pointer count 2 */
/* Pointers to arrays of character types of different signedness stay
   errors (#418), as in GCC 14. */
typedef unsigned char U4[4];
U4 *f(char (*p)[4]) { return p; }
void g(signed char (*p)[4]) { char (*q)[4] = p; (void)q; }
