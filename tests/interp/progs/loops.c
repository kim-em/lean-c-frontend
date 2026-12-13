/* Loops with break and continue. */
#include <stdio.h>
int main(void) {
  int s = 0;
  for (int i = 0; i < 100; i++) { if (i % 3 == 0) continue; if (i > 50) break; s += i; }
  printf("%d\n", s);
  int k = 10; while (k --> 0) { if (k == 5) continue; s -= k; } printf("%d %d\n", s, k);
  int d = 0; do { d += 2; if (d == 6) continue; } while (d < 10); printf("%d\n", d);
  int count = 0;
  for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) { if (b > a) break; count++; }
  printf("%d\n", count);
  for (;;) { if (++count > 20) break; }
  printf("%d\n", count);
  int z = 0; while (1) { z++; if (z == 4) break; } printf("%d\n", z);
  return 0;
}
