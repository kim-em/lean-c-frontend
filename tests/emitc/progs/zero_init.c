/* Zero-filling of partially initialised automatic aggregates. */
#include <stdio.h>
#include <string.h>
struct s { int a; double d; char name[6]; struct { short x, y; } in; };
union u { char c[3]; long l; };
int main(void) {
  int big[1000] = { 1, 2 };
  struct s arr[4] = { { 1 }, [2] = { .name = "two" } };
  struct s one = { .in.y = 5 };
  union u un = { .l = 0x4142434445464748L };
  union u uz = { { 'a' } };
  char text[16] = "hi";
  long sum = 0;
  for (int i = 0; i < 1000; i++) sum += big[i];
  printf("%ld %d %g %s %d\n", sum, arr[0].a, arr[1].d, arr[2].name, arr[3].in.x);
  printf("%d %d %d %g %d\n", one.a, one.in.x, one.in.y, one.d, one.name[5]);
  printf("%lx %c %d %d\n", un.l, uz.c[0], uz.c[1], uz.c[2]);
  printf("%s %d %zu\n", text, text[15], strlen(text));
  struct s copy = arr[2];
  memset(&copy, 0, sizeof copy);
  return copy.a + big[999] + (int)sum;
}
