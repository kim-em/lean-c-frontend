/* Initialisers: designated, nested, partial zero-fill, string, overriding. */
#include <stdio.h>
struct in { int a; char b[4]; };
struct out { struct in i; int arr[3]; double d; };
static struct out G = { .arr = {1, 2, 3}, .i.b = "xy", .d = 2.5 };
int gz[4] = { [3] = 4, [1] = 2 };
int main(void) {
  struct out o = { {1, "ab"}, {4}, 1.5 };
  printf("%d %s %d %d %d %g\n", o.i.a, o.i.b, o.arr[0], o.arr[1], o.arr[2], o.d);
  printf("%d %s %d %d %g\n", G.i.a, G.i.b, G.arr[2], G.i.b[3], G.d);
  int a[5] = { 1, [3] = 3, 4 };
  for (int i = 0; i < 5; i++) printf("%d", a[i]);
  printf("\n");
  int ov[3] = { [0] = 1, [1] = 2, [0] = 9 };
  printf("%d %d %d\n", ov[0], ov[1], ov[2]);
  char s[8] = "abc"; printf("%s %d\n", s, s[7]);
  char t[] = { 'h', 'i', 0 }; printf("%s %zu\n", t, sizeof t);
  int m[2][3] = { {1}, [1] = {4, 5} };
  printf("%d %d %d %d\n", m[0][0], m[0][2], m[1][1], m[1][2]);
  struct in arr[] = { {1, "a"}, [2] = {3, "c"} };
  printf("%zu %d %s %s\n", sizeof arr / sizeof arr[0], arr[1].a, arr[2].b, arr[0].b);
  int scalar = { 7 }; printf("%d %d %d\n", scalar, gz[1], gz[2]);
  struct in fromvar = o.i; printf("%s\n", fromvar.b);
  int x = 3; int dyn[3] = { x, x * 2, x * 3 }; printf("%d\n", dyn[0] + dyn[1] + dyn[2]);
  return 0;
}
