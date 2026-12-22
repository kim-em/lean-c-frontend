/* expect: decl.conflicting-types at 4:51 */
/* The hidden file-scope x is the same object (C11 6.2.2p2, 6.2.2p4), so
   its type must be compatible (6.7p4). */
int x = 5; int f(void) { int x = 3; { extern long x; return x; } }
