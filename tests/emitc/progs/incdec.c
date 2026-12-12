/* Increment and decrement on every kind of lvalue. */
#include <stdio.h>
struct s { int i; double d; char *p; unsigned bf : 3; };
int main(void) {
  struct s v = { 1, 1.5, "abc", 7 };
  struct s *sp = &v;
  int a[3] = { 0 };
  int i = 0;
  a[i++]++;
  ++a[++i];
  v.i++; ++v.d; v.p++; v.bf++;
  sp->i--; --sp->d; sp->p--; --sp->bf;
  float f = 0.5f; f++;
  char c = 127; c++;
  _Bool b = 0; b++; b++;
  long la[2] = { 0, 0 }; long *lp = la; lp++;
  printf("%d %d %d %d %g %s %u %g %d %d %ld\n", a[0], a[1], i, v.i, v.d, v.p, v.bf, f, c, b, (long)(lp - la));
  return v.bf;
}
