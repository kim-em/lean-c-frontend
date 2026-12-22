/* A conditional whose condition is an integer constant under conversions,
   as the final expression of a statement expression (#392's fold, Codex
   review of the restore of #392 and #412): the conversions are applied
   before the arm is chosen. GCC 14 (black-box tests): `(unsigned char)256`
   is 0 and chooses `b`, `(signed char)128` is -128 and chooses `a`,
   `(_Bool)256` is 1, `(unsigned char)(_Bool)2` is 1, as lvalues and as
   values. A discarded arm's declarations are still those of the body
   (`--emit=locals-check`). */
#include <stdio.h>
int main(void) {
  int a = 1, b = 2, x = 3;
  int r = ({ (unsigned char)256 ? a : b; });
  ({ (unsigned char)256 ? a : b; }) = 20;
  ({ (signed char)128 ? a : b; }) += 100;
  ({ (_Bool)256 ? a : b; }) += 1000;
  ({ (unsigned char)(_Bool)2 ? a : b; }) += 10000;
  ({ (unsigned short)65536 ? a : b; }) += 300;
  int d = ({ 1 ? x : ({ int dead = 2; dead; }); });
  ({ 0 ? ({ int gone = 4; gone; }) : x; }) = 9;
  int k = ({ 1 ? ({ int kept = 5; kept; }) : ({ int dead2 = 6; dead2; }); });
  printf("%d %d %d %d %d %d\n", r, a, b, d, x, k);
  return ({ (unsigned char)256 ? a : b; }) == b ? 0 : 1;
}
