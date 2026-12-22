/* An inline definition (with no external one in this translation unit)
   with a parameter whose bound, over elements of size 0, the body refers
   to (#207, Codex review): the output refers to the bound through the
   parameter's type, and no file-scope object. When the declarator stored
   the bound to an internal thread-local object for the body to read back,
   the body of the inline definition referred to internal linkage (C11
   6.7.4p3), which GCC warns about. */
#include <stdio.h>
struct E {};
int m(int);
inline int g(int n, void *p, __typeof__(*(struct E (*)[m(n)])p) *q, int (*r)[m(n)]) {
  return (int)sizeof *q + (q != 0);
}
int m(int v) { return v; }
int main(void) {
  printf("%d\n", m(3));
  return 0;
}
