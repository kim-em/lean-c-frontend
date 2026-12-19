/* expect: expr.sizeof-incomplete */
/* A file-scope declaration after a block-scope one, which is not visible
   there, has its own type (C11 6.2.7p4; #369). */
int f(void) { { extern int a[4]; return sizeof a; } }
extern int a[];
int g(void) { return sizeof a; }
