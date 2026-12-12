/* Address constants in static initialisers. */
#include <stdio.h>
struct node { int v; struct node *next; };
static struct node c3 = { 3, 0 }, c2 = { 2, &c3 }, c1 = { 1, &c2 };
int arr[5] = { 10, 20, 30, 40, 50 };
int *mid = &arr[2];
int *past = arr + 5;
const char *msg = "global string";
const char *tail = "abcdef" + 3;
struct pair { int *p; const char *s; } pairs[2] = { { &arr[4], "x" }, { arr, "y" } };
static int twice(int x) { return 2 * x; }
int (*fp)(int) = twice;
long addr_as_int_diff(void) { return (long)(past - mid); }
int main(void) {
  for (struct node *n = &c1; n; n = n->next) printf("%d", n->v);
  printf("\n%d %d %ld\n", *mid, past[-1], addr_as_int_diff());
  printf("%s %s %d%s %d%s\n", msg, tail, *pairs[0].p, pairs[0].s, *pairs[1].p, pairs[1].s);
  printf("%d\n", fp(21));
  return 0;
}
