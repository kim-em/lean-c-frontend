/* expect: conv.pointer-to-int at 5:32 */
/* C11 6.5.16.2p1: for +=, an arithmetic left operand needs an arithmetic
   right operand (with -fpermissive, a warning). The diagnostic is at the
   operator, as in GCC. */
long f(int *p) { long x = 1; x += p; return x; }
