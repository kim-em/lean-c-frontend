/* Large structures by value, arrays inside structures, self-referential lists. */
#include <stdio.h>
#include <stdlib.h>
struct big { int data[16]; char tag[8]; };
struct big make(int seed) {
  struct big b;
  for (int i = 0; i < 16; i++) b.data[i] = seed * i;
  b.tag[0] = 'a' + seed; b.tag[1] = 0;
  return b;
}
int total(struct big b) { int s = 0; for (int i = 0; i < 16; i++) s += b.data[i]; return s; }
struct cell { int v; struct cell *next; };
int main(void) {
  struct big x = make(2), y;
  y = x;
  y.data[0] = 1000;
  printf("%d %d %s %s\n", total(x), total(y), x.tag, make(3).tag);
  struct cell *head = 0;
  for (int i = 0; i < 5; i++) {
    struct cell *c = malloc(sizeof *c);
    c->v = i; c->next = head; head = c;
  }
  int s = 0;
  while (head) { struct cell *n = head->next; s = s * 10 + head->v; free(head); head = n; }
  printf("%d\n", s);
  return total(make(1)) % 256;
}
