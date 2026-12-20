/* expect: profile.vla at 4:48 */
/* A size expression that `_Alignof` drops (#386); without the profile,
   the node is marked (erasedVM). */
int f(void) { int n = 0; (void)_Alignof(int (*)[++n]); return n; }
