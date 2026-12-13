/* Structures: assignment, passing, returning, nesting, arrow. */
#include <stdio.h>
struct point { int x, y; };
struct rect { struct point a, b; const char *name; };
struct point mk(int x, int y) { struct point p = { x, y }; return p; }
int area(struct rect r) { return (r.b.x - r.a.x) * (r.b.y - r.a.y); }
void grow(struct rect *r, int d) { r->b.x += d; r->b.y += d; }
int main(void) {
  struct rect r = { mk(1, 2), { 5, 7 }, "box" };
  struct rect s = r;
  grow(&s, 2);
  printf("%d %d %s\n", area(r), area(s), s.name);
  struct point *pp = &s.a;
  pp->x = 0;
  printf("%d %d\n", s.a.x, (&s)->b.y);
  struct rect arr[2] = { [1] = { .name = "second", .b.y = 4 } };
  printf("%d %s %d\n", arr[1].b.y, arr[1].name, arr[0].a.x);
  return mk(3, 4).y;
}
