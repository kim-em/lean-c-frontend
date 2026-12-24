/* A chain of __typeof__ declarations, each type twice the one before as a
   tree: the summary prints the types of more than 256 nodes by generated
   names (#526). A small type, and a typedef name, print as before. */
typedef int (*fp)(int);
fp t0;
const int *volatile small[3];
int (*f0)(int);
__typeof__(f0) (*f1)(__typeof__(f0));
__typeof__(f1) (*f2)(__typeof__(f1));
__typeof__(f2) (*f3)(__typeof__(f2));
__typeof__(f3) (*f4)(__typeof__(f3));
__typeof__(f4) (*f5)(__typeof__(f4));
__typeof__(f5) (*f6)(__typeof__(f5));
__typeof__(f6) (*f7)(__typeof__(f6));
__typeof__(f7) (*f8)(__typeof__(f7));
__typeof__(f8) (*f9)(__typeof__(f8));
__typeof__(f9) *const arr[2];
