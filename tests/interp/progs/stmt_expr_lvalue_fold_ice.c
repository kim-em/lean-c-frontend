/* A statement expression that GCC folds to an lvalue (#447): through a
   conditional expression whose condition is any integer constant
   expression (`(1 + 1)`, `!0`, `1 == 1`, `0 || 0`, `sizeof (int)`,
   `(int)0.5`, with conversions applied: `(unsigned char)256` and
   `(_Bool)2`), and past a `sizeof` or `_Alignof` of a variably modified
   type, whose size expression is not evaluated (`n` stays 0) and whose
   marked node the value keeps. */
#include <stdio.h>
int f(int x) { int n = 0; (void)({ (sizeof(int (*)[++n]), x); }); return 1 / (n + 1); }
int g(int x) { int n = 0; ({ (_Alignof(int (*)[++n]), x); }) = 2; return x * 10 + n; }
int main(void) {
  int a = 1, b = 2, n = 0;
  int arr[3] = {0};
  ({ (1 + 1) ? a : b; }) = 10;
  ({ !0 ? a : b; }) += 1;
  ({ 1 == 1 ? a : b; })++;
  ({ 0 || 0 ? a : b; }) = 20;
  ({ sizeof(int) ? a : b; }) += 3;
  ({ (int)0.5 ? a : b; }) += 4;
  ({ (unsigned char)256 ? a : b; }) += 5;
  ({ (_Bool)2 ? a : b; }) += 6;
  ({ sizeof(int (*)[++n]) ? a : b; }) += 100;
  ({ (sizeof(int (*)[++n]), a); }) += 1000;
  int *pa = &({ (sizeof(int (*)[++n]), a); });
  ({ (sizeof(int (*)[++n]), arr); })[1] = 7;
  printf("%d %d %d %d %d %d %zu\n", a, b, n, f(3), g(1), arr[1] + (pa == &a),
         sizeof ({ (sizeof(int (*)[++n]), arr); }));
  return 0;
}
