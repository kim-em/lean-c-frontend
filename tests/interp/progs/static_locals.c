/* Static locals and globals. */
#include <stdio.h>
int g = 5;
static int calls;
static int counter(void) { static int n = 10; calls++; return n++; }
static int *addr(void) { static int x = 1; return &x; }
int arr[5] = {1, 2};
int main(void) {
  for (int i = 0; i < 3; i++) printf("%d ", counter());
  printf("\n%d %d\n", calls, g);
  *addr() += 41; printf("%d\n", *addr());
  printf("%d %d %d\n", arr[0], arr[1], arr[4]);
  g++;
  static const char msg[] = "static msg"; puts(msg);
  return g;
}
