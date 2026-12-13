/* Block-scope objects: each loop iteration gets a fresh object. */
#include <stdio.h>
int main(void) {
  int sum = 0;
  for (int i = 0; i < 5; i++) {
    int x;            /* indeterminate at each entry, but always assigned before use */
    x = i * 3;
    int y = x + 1;
    int *p = &y;
    *p += 1;
    sum += *p;
  }
  printf("%d\n", sum);
  int *keep = 0; int outer = 9;
  { int inner = 4; keep = &outer; outer += inner; }
  printf("%d\n", *keep);
  for (int i = 0; i < 3; i++) { static int counter; int local = 0; counter++; local++; printf("%d %d\n", counter, local); }
  return 0;
}
