/* Flexible array members, zero-length arrays and empty structures (GNU). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct msg { int len; char data[]; };
struct old { int n; int items[0]; };
struct empty {};
struct holder { struct empty e; int v; };
int main(void) {
  struct msg *m = malloc(sizeof(struct msg) + 6);
  m->len = 5;
  memcpy(m->data, "hello", 6);
  struct old *o = malloc(sizeof(struct old) + 3 * sizeof(int));
  o->n = 3;
  for (int i = 0; i < 3; i++) o->items[i] = i * 7;
  struct holder h = { {}, 4 };
  printf("%s %d %zu %d %zu %zu %d\n", m->data, m->len, sizeof(struct msg), o->items[2],
         sizeof(struct old), sizeof(struct empty), h.v);
  int r = m->len + o->items[1];
  free(m); free(o);
  return r;
}
