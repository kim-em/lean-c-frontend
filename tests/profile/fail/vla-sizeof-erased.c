/* expect: profile.vla at 4:48 */
/* A size expression that `sizeof` drops (#386): the operand has type `int`;
   without the profile, the node is marked (erasedVM). */
int f(void) { int n = 0; (void)sizeof(((int (*)[++n])0) == 0); return 1/n; }
