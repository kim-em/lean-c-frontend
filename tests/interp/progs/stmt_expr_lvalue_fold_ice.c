/* A statement expression that GCC folds to an lvalue (#447): through a
   conditional expression whose condition is any integer constant
   expression (`(1 + 1)`, `!0`, `1 == 1`, `0 || 0`, `sizeof (int)`,
   `(int)0.5`, with conversions applied: `(unsigned char)256` and
   `(_Bool)2`). Past a `sizeof` or `_Alignof` of a variably modified type,
   whose size expression is not evaluated (`n` stays 0), it is a value,
   which keeps the marked node (a use that needs the lvalue is refused,
   tests/elab/fail/stmt-expr-lvalue-erased-vm*.c), but in a static
   initialiser, which keeps no marker: there it is the lvalue. */
#include <stdio.h>
int glob = 5;
int f(int x) { int n = 0; (void)({ (sizeof(int (*)[++n]), x); }); return 1 / (n + 1); }
int g(int x) {
  int n = 0;
  int y = ({ (_Alignof(int (*)[++n]), x); }) + ({ sizeof(int (*)[++n]) ? x : 0; });
  return y * 10 + n;
}
int h(void) {
  int n = 0;
  register int r = 4;
  int y = ({ (sizeof(int (*)[++n]), ({ (sizeof(int (*)[++n]), r); })); });
  static int *ps = &({ (sizeof(int (*)[++n]), glob); });
  return y + n + (ps == &glob);
}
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
  ({ (sizeof(int (*)[++n]), arr); })[1] = 7;
  printf("%d %d %d %d %d %d %d %zu\n", a, b, n, f(3), g(1), h(), arr[1],
         sizeof ({ (sizeof(int (*)[++n]), arr); }));
  return 0;
}
