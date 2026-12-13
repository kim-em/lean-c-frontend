/* continue in do-while and for loops; nested breaks out of switch in loop. */
#include <stdio.h>
int main(void) {
  int i = 0, n = 0;
  do { i++; if (i % 2) continue; n += i; } while (i < 10);
  printf("%d %d\n", i, n);
  int hits = 0;
  for (int k = 0; k < 10; k++) {
    switch (k % 4) {
    case 0: continue;
    case 1: hits += 1; break;
    case 2: hits += 10; break;
    default: hits += 100;
    }
    hits++;
  }
  printf("%d\n", hits);
  int found = -1;
  for (int a = 0; a < 5 && found < 0; a++) for (int b = 0; b < 5; b++) if (a * b == 6) { found = a * 10 + b; break; }
  printf("%d\n", found);
  return 0;
}
