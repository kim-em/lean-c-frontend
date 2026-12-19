/* expect: decl.linkage-conflict at 4:57 */
/* The local x hides the static one, so the extern has external linkage
   (C11 6.2.2p4): both linkages for x (6.2.2p7; GCC rejects it). */
static int x = 5; int f(void) { int x = 3; { extern int x; return x; } }
