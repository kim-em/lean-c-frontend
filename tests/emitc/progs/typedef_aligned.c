/* Alignment from an aligned typedef of an untagged structure: GCC aligns
   the typedef without rounding its size up. */
#include <stdio.h>
typedef struct { char x; } T __attribute__((aligned(32)));
typedef struct { char x; int y; } V __attribute__((aligned(64)));
struct A { T *p; V v; char after; };
T g = { 'g' };
V v = { 'v', 7 };
struct A a = { &g, { 'a', 8 }, 'z' };
int main(void) {
  printf("%zu %zu %zu %zu %zu %zu\n", sizeof(T), _Alignof(T), sizeof(V), _Alignof(V),
         sizeof(struct A), __builtin_offsetof(struct A, after));
  printf("%d %d %c %c %d %c\n", (int)((unsigned long)&g % 32), (int)((unsigned long)&v % 64),
         a.p->x, a.v.x, a.v.y, a.after);
  return 0;
}
