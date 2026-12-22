/* expect: decl.conflicting-types -std=c17 at 6:5 */
/* A block-scope declaration that is no longer in scope still declares the
   function (C11 6.2.2p2), so a later declaration must be compatible with
   it (6.2.7p2), as GCC 14 requires (#398). */
static void hidden(void) { extern int f(unsigned char *); }
int f(int);
