/* Renaming never picks a name already taken: a local that hides a global
   when x, x_1, ..., x_7 are all file-scope names, and many block scopes
   that declare the same enumerator. */
#include <stdio.h>
int x = 1, x_1 = 2, x_2 = 3, x_3 = 4, x_4 = 5, x_5 = 6, x_6 = 7, x_7 = 8;
static int f(void) { int x = 5; return x + x_7; }
static int g(int k) {
  int r = 0;
  { enum { A = 1 }; r += A * k; }
  { enum { A = 2 }; r += A * k; }
  { enum { A = 3 }; r += A * k; }
  { enum { A = 4 }; r += A * k; }
  { enum { A = 5 }; r += A * k; }
  { enum { A = 6 }; r += A * k; }
  { enum { A = 7 }; r += A * k; }
  { enum { A = 8 }; r += A * k; }
  { enum { A = 9 }; r += A * k; }
  { enum { A = 10 }; r += A * k; }
  return r;
}
int main(void) {
  printf("%d %d %d\n", f(), g(1), x + x_1 + x_2 + x_3 + x_4 + x_5 + x_6);
  return f();
}
