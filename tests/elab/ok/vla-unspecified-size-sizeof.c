/* The size of a variable length array of unspecified size `[*]` in a later
   parameter of a prototype (C11 6.7.6.2p4-5): the size is not an integer
   constant expression, so the array is treated as `[*]` too, and the
   expression is never evaluated. GCC takes the length as 0 (#63). */
void f(int (*p)[*], int q[sizeof *p]);
void g(int (*p)[*], int q[sizeof (*p)[0] + sizeof *p]);
void h(int (*p)[*][*], int q[sizeof **p], int (*r)[sizeof *p]);
void k(int n, int (*p)[*], int (*q)[sizeof *p][n]);
void z(int (*p)[*], int q[sizeof *p]);
void z(int (*p)[3], int q[2]) { (void)p; (void)q; }
int m(int n, void (*fp)(int (*p)[*], int q[sizeof *p])) { (void)fp; return n; }
/* In a nested prototype of a definition's parameter, `[*]` is allowed. */
void n(void (*g)(int a[sizeof (int[*])], int (*b)[*])) { (void)g; }
