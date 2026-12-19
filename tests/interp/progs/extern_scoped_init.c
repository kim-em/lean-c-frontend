/* An array of unknown size that its initialiser completes: incomplete in
   its own initialiser (C11 6.2.1p7, 6.7.9p22), complete after it, in the
   file scope and in a block-scope extern declaration of it that sees it,
   but not in one whose prior declaration a local hides (C11 6.2.7p4;
   #363 with #347's sizing). */
#include <stdio.h>
int a[] = { 1, 2, 3 };
int sa = sizeof a;
int b[] = { 1, _Generic(&b, int (*)[1]: 5, default: 6), 3 };
int sb = sizeof b;
static const unsigned long long lv[][2] = { { 1, 2 }, { 3, 4 } };
int nl = sizeof lv / sizeof lv[0];
int visible(void) { extern int a[]; return sizeof a; }
int hidden(void) { int a = 0; { extern int a[]; return _Generic(&a, int (*)[2]: 1, default: 2); } }
int main(void) {
  printf("%d %d %d %d %d %d %d\n", sa, b[1], sb, nl, visible(), hidden(), (int)lv[1][1]);
  return 0;
}
