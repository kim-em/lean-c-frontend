/* expect: expr.vla-unspecified */
/* GCC rejects it too, taking the size of int[*] as 0. */
void f(int (*p)[*], int q[p - p]);
