/* Designated, nested and brace-elided initialisers, automatic and static. */
#include <stdio.h>
struct in { int a[3]; char c; };
struct out { int n; struct in in[2]; double d; };
static struct out s1 = { 1, { { { 1, 2, 3 }, 'x' }, [1].a[2] = 9, [1].c = 'y' }, 2.5 };
static struct out s2 = { 2, 1, 2, 3, 'p', 4, 5, 6, 'q', 0.5 };
static int arr[10] = { [2] = 5, [7] = 1, 8, [0 ... 1] = 3 };
static struct in overr = { .a = { 1, 2 }, .a[1] = 20, .c = 'z' };
void show(const struct out *o) {
  printf("%d:", o->n);
  for (int i = 0; i < 2; i++)
    printf(" [%d %d %d %c]", o->in[i].a[0], o->in[i].a[1], o->in[i].a[2], o->in[i].c ? o->in[i].c : '-');
  printf(" %g\n", o->d);
}
int main(void) {
  show(&s1); show(&s2);
  struct out a = { .in[1] = { { 4 }, 'k' }, .n = 3 };
  struct out b = { 4, { 7, 8 }, .d = 1.25 };
  show(&a); show(&b);
  for (int i = 0; i < 10; i++) printf("%d ", arr[i]);
  printf("\n%d %d %d %c\n", overr.a[0], overr.a[1], overr.a[2], overr.c);
  int local[6] = { [4] = 4, 1, [1] = 7 };
  for (int i = 0; i < 6; i++) printf("%d ", local[i]);
  printf("\n");
  int scalar = { 42 };
  struct in zero = {};
  return scalar + zero.a[2] + local[5];
}
