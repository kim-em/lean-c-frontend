/* A circular queue in a struct, with modular index arithmetic. */
#include <stdio.h>
#define CAP 5
struct ring { int buf[CAP]; unsigned head, tail, size; };
static int push(struct ring *r, int v) { if (r->size == CAP) return 0; r->buf[r->tail] = v; r->tail = (r->tail + 1) % CAP; r->size++; return 1; }
static int pop(struct ring *r, int *out) { if (!r->size) return 0; *out = r->buf[r->head]; r->head = (r->head + 1) % CAP; r->size--; return 1; }
int main(void) {
  struct ring r = {0};
  int v, total = 0;
  for (int i = 0; i < 8; i++) if (!push(&r, i)) printf("full at %d\n", i);
  for (int i = 0; i < 3; i++) if (pop(&r, &v)) total += v;
  for (int i = 10; i < 13; i++) push(&r, i);
  while (pop(&r, &v)) printf("%d ", v);
  printf("\n%d %u\n", total, r.size);
  return 0;
}
