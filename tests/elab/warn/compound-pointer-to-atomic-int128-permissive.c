/* expect: conv.pointer-to-int -fpermissive */
/* gcc: makes integer from pointer without a cast */
/* On an atomic integer that is not lock-free, x += p is a compare-exchange
   loop through the generic libatomic functions (docs/AST.md, Atomic
   operations), as GCC's. */
_Atomic __int128 x;
__int128 f(int *p) { return x += p; }
