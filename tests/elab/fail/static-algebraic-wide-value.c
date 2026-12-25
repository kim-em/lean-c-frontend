/* expect: init.not-constant */
/* An address extended to an integer wider than a pointer (#631) is a
   constant only where its extension cancels out (GCC: not constant). */
int g;
__extension__ __int128 q = (__int128)(long)&g;
