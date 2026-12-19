/* expect: decl.linkage-conflict at 4:55 */
/* An extern declaration in the scope of a block-scope static object of the
   same name (C11 6.7p3), with a file-scope x of external linkage. */
int x = 5; int f(void) { static int x = 3; extern int x; return x; }
