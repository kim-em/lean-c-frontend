/* expect: profile.vla at 4:46 */
/* A size expression that `sizeof` drops (#386), of a pointer type name;
   without the profile, the node is marked (erasedVM). */
int f(void) { int n = 0; (void)sizeof(int (*)[++n]); return n; }
