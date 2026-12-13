/* Flexible array members, anonymous members, offsetof and _Generic. */
#include <stdio.h>
#include <stdlib.h>
#include <stddef.h>
struct vec { int n; int data[]; };
struct anon { int tag; union { int i; float f; }; struct { short lo, hi; }; };
#define KIND(x) _Generic((x), int: "int", double: "double", char *: "string", default: "other")
int main(void) {
  struct vec *v = malloc(sizeof *v + 5 * sizeof(int));
  v->n = 5; for (int i = 0; i < v->n; i++) v->data[i] = i * 10;
  int s = 0; for (int i = 0; i < v->n; i++) s += v->data[i];
  printf("%d %zu\n", s, sizeof(struct vec));
  free(v);
  struct anon a = { .tag = 1, .i = 5, .lo = 2, .hi = 3 };
  printf("%d %d %d %d %zu\n", a.tag, a.i, a.lo, a.hi, offsetof(struct anon, hi));
  printf("%s %s %s %s\n", KIND(1), KIND(1.0), KIND((char *)"x"), KIND(1L));
  __typeof__(s) t = 9; printf("%d\n", t);
  return 0;
}
