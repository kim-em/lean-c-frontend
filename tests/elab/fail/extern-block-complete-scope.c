/* expect: expr.sizeof-incomplete */
/* A block-scope extern declaration completes the array in its block only
   (C11 6.2.7p4, 6.2.1p4; #369): after it, a is incomplete again. */
extern int a[];
int f(void) { { extern int a[4]; } return sizeof a; }
int a[4];
