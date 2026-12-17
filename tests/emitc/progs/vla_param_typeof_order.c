/* A `typeof` operand of variably modified type among the parameters is
   evaluated where its declarator is, after the bounds of the earlier
   parameters and before those of the later ones: the output prints it as
   `__typeof__` of the operand in that declarator, rather than evaluating
   it in the body after every declarator (#207). */
#include <stdio.h>
static char log_[32];
static int li;
static int mark(int ch, int v) { log_[li++] = (char)ch; return v; }
static void show(void) { log_[li] = 0; printf("%s\n", log_); li = 0; }
void e(int n, int (*p)[n], __typeof__(*p) *q, int (*r)[n]) { }
int f(int n, int (*p)[mark('a', n)], __typeof__(p[mark('b', 0)]) *q, int (*r)[mark('c', n)]) {
  return (q == p) + (int)(sizeof *r / sizeof (*r)[0]);
}
/* With a bound of its own, evaluated after the operand. */
int g(int n, int (*p)[mark('a', n)], __typeof__(p[mark('b', 0)]) (*q)[mark('c', n)], int (*r)[mark('d', n)]) {
  return (int)(sizeof *q / sizeof (*q)[0][0]);
}
/* Two in a row, and one in a qualified type. */
int h(int n, int (*p)[mark('a', n)], __typeof__(p[mark('b', 0)]) *q, __typeof__(q[mark('c', 0)]) *s,
      const __typeof__(p[mark('d', 0)]) *t, int (*r)[mark('e', n)]) {
  return (s == p) + ((const void *)t == (const void *)p);
}
/* A parameter whose bound the body reads is split. */
int k(int n, int (*p)[mark('a', n)], __typeof__(p[mark('b', 0)]) *q, int (*r)[mark('c', n)]) {
  return (int)(sizeof *p / sizeof (*p)[0] + sizeof *q / sizeof (*q)[0]);
}
int main(void) {
  int a[2];
  int aa[2][2];
  e(2, &a, &a, &a);
  printf("%d ", f(2, &a, &a, &a)); show();
  printf("%d ", g(2, &a, &aa, &a)); show();
  printf("%d ", h(2, &a, &a, &a, (const int (*)[2])&a, &a)); show();
  printf("%d ", k(2, &a, &a, &a)); show();
  return 0;
}
