/* A split parameter whose bound is behind a function return type, an
   atomic pointer or a plain pointer, with elements of size 0: its
   dimension cannot be recomputed as `sizeof (D) / sizeof (D)[0]`, which is
   0 / 0, so the body sets the bound from its size expression again (review
   of #217). */
#include <stdio.h>
struct E {};
static struct E e3[2][3];
static struct E (*get(void))[3] { return &e3[0]; }
int f(int n, struct E (*(*p)(void))[n]) { return (int)sizeof *p() + n; }
int g(int n, struct E (*_Atomic p)[n]) { return (int)sizeof *p + n; }
int h(int n, struct E (*p)[n]) { return (int)sizeof *p + n; }
int main(void) { printf("%d %d %d\n", f(3, get), g(3, &e3[0]), h(3, &e3[0])); return 0; }
