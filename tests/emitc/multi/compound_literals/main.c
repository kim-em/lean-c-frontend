#include <stdio.h>
extern int *const evens;
struct pair { int a, b; };
extern struct pair *const pairs;
extern const char *const *const words;
int sum_pair(struct pair);
int main(void) {
  evens[1] += 40;
  int total = 0;
  for (int i = 0; i < 3; i++) total += sum_pair((struct pair){ i, pairs[i & 1].b });
  printf("%d %d %d %s %s\n", evens[1], evens[4], total, words[2], words[0]);
  return 0;
}
