/* Compound literals at block and file scope. */
#include <stdio.h>
struct pt { int x, y; };
static int *gp = (int[]){ 4, 5, 6 };
static struct pt *gq = &(struct pt){ 7, 8 };
int sum(const int *a, int n) { int s = 0; while (n--) s += a[n]; return s; }
int dist(struct pt p) { return p.x * p.x + p.y * p.y; }
int main(void) {
  int *p = (int[]){ 1, 2, 3 };
  printf("%d %d %d\n", p[0], p[2], sum((int[]){ 10, 20, 30, 40 }, 4));
  printf("%d %d\n", dist((struct pt){ 3, 4 }), dist((struct pt){ .y = 2 }));
  struct pt *q = &(struct pt){ 1 };
  q->y = 9;
  printf("%d %d %d %d\n", q->x, q->y, gp[1], gq->y);
  for (int i = 0; i < 3; i++) {
    int *r = (int[2]){ i, i * i };
    printf("%d ", r[1]);
  }
  const char *s = (const char[]){ "lit" };
  char (*cs)[4] = &(char[4]){ "abc" };
  printf("%s %s %d\n", s, *cs, (int)sizeof((char[]){ "four" }));
  return ((struct pt){ 5, 6 }).y;
}
