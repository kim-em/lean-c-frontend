#include <stdio.h>
extern int hits, level;
extern int ring[1];
extern int seen[8];
/* An internal object of the same name as defs.c's, distinct from it. */
static int private_count = 100;
void note(int);
int private_total(void);
int main(void) {
  for (int i = 0; i < 10; i++) note(i * 3);
  int sum = 0;
  for (int i = 0; i < 8; i++) sum += seen[i] * (i + 1);
  printf("%d %d %d %d %d %d\n", hits, level, ring[0], sum, private_total(), private_count);
  return hits == 10 ? 0 : 1;
}
