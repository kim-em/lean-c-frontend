/* Review of #207: a `typeof` operand among the parameters is printed in a
   declarator only in the simple cases. Two operands of consecutive
   parameters go to their own declarators (finding 1); an operand with a
   type name with bounds drops its nested bound with the statement
   (finding 5); in a K&R definition whose declarations put `p` before a
   parameter sharing its bound, `p` stays first (finding 2). */
#include <stdio.h>
static char log_[32];
static int li;
static int mark(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
static int m(void) { return 0; }
int f1(int n, int (*p)[mark('a', n)], __typeof__((mark('b', 0), p)) *q, __typeof__(q[mark('c', 0)][0]) *r,
       int (*s)[mark('d', n)]) {
  return (r == 0) + (s == 0);
}
int f5(int n, int (*p)[mark('a', n)], __typeof__(p[mark('b', (int)sizeof (int[mark('x', n)]) * 0)]) *q,
       int (*r)[mark('c', n)]) {
  return (q == p) + (r == p);
}
/* (GCC does not evaluate a K&R parameter's size expressions on entry, so
   these have none with side effects.) */
int f2(q, p, r, n) int n; int (*p)[n]; __typeof__(p[m()]) *q; int (*r)[n]; { return (q == p) + (r == p); }
int main(void) {
  int a[2];
  int (*pa)[2] = &a;
  printf("%d ", f1(2, &a, &pa, &a, &a)); show();
  printf("%d ", f5(2, &a, &a, &a)); show();
  printf("%d\n", f2(&a, &a, &a, 2));
  return 0;
}
