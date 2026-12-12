/* goto, labels, loops with break and continue. */
#include <stdio.h>
int main(void) {
  int i = 0, sum = 0;
again:
  sum += i;
  if (++i < 5) goto again;
  printf("%d\n", sum);
  for (int j = 0; j < 10; j++) {
    if (j % 2) continue;
    if (j > 6) break;
    printf("%d ", j);
  }
  printf("\n");
  int k = 0;
  while (1) { if (k++ >= 3) break; }
  do { k += 10; } while (k < 40);
  printf("%d\n", k);
  for (int a = 0; a < 3; a++)
    for (int b = 0; b < 3; b++) {
      if (b == a) continue;
      if (a + b == 3) goto done;
      printf("(%d,%d)", a, b);
    }
done:
  printf("\n");
  int n = 0;
  for (;;) { n++; if (n == 7) break; }
  goto skip;
  n = 100;
skip:
  { int z = n * 2; printf("%d\n", z); }
  return n;
}
