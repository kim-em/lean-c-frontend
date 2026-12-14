#include <stdio.h>
int next_id(void);
int *shared_slot(void);
const char *name_of(int);
int depth(int);
static int next_local(void) { static int id; return id += 7; }
int main(void) {
  int a = next_id(), b = next_id();
  *shared_slot() = 42;
  int *p = shared_slot();
  (*p)++;
  int c = next_local(), d = next_local();
  int e = depth(3), f = depth(1);
  printf("%d %d %d %d %d %s %s %d %d\n", a, b, *shared_slot(), c, d, name_of(2), name_of(9), e, f);
  return 0;
}
