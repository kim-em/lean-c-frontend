/* expect: decl.linkage-conflict at 4:64 */
/* A block-scope static object (no linkage) hides the file-scope static x:
   the extern has external linkage (C11 6.2.2p4, 6.2.2p7). */
static int x = 5; int f(void) { static int x = 3; { extern int x; return x; } }
