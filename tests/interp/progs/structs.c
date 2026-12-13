/* Structures: copy by assignment, argument and return. */
#include <stdio.h>
struct pt { int x, y; };
struct rect { struct pt a, b; char name[8]; };
static struct pt add(struct pt p, struct pt q) { p.x += q.x; p.y += q.y; return p; }
static struct rect mk(int w) { struct rect r = { {0, 0}, {w, w * 2}, "box" }; return r; }
static int area(const struct rect *r) { return (r->b.x - r->a.x) * (r->b.y - r->a.y); }
int main(void) {
  struct pt p = {1, 2}, q = {10, 20};
  struct pt r = add(p, q);
  printf("%d %d %d %d\n", r.x, r.y, p.x, p.y);
  struct rect R = mk(3), S;
  S = R; S.name[0] = 'B'; S.b.x = 5;
  printf("%s %s %d %d\n", R.name, S.name, area(&R), area(&S));
  printf("%d\n", mk(4).b.y);
  struct pt arr[3] = { [1] = {7, 8} };
  arr[2] = arr[1]; arr[2].y++;
  for (int i = 0; i < 3; i++) printf("(%d,%d)", arr[i].x, arr[i].y);
  printf("\n%zu\n", sizeof(struct rect));
  return area(&S) % 256;
}
