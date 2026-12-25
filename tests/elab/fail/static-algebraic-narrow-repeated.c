/* expect: init.not-constant */
/* An extension that narrowing exposes twice (#631) is one part, with the
   sum of the coefficients: here the address of g is left once, and the
   low bits of an address are no constant (GCC: not constant). */
__extension__ typedef unsigned __int128 U;
int g;
unsigned long q = (unsigned long)((U)(unsigned long)(unsigned)&g + (U)(unsigned)&g)
                  - (unsigned long)(unsigned)&g;
