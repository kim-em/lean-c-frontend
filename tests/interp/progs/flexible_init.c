/* GNU static initialisers of flexible array members (#214): the elements are
   part of the object, which reads and writes them, through pointers too. */
#include <stdio.h>
#include <string.h>
struct str { int rc; unsigned sz; char data[]; };
struct arr { long n; int v[]; };
static struct str hello = { 1, 6, "hello" };
const struct str world = { .data = "world!", .sz = 7 };
struct arr nums = { 3, { 10, 20, 30 } };
struct arr sparse = { 6, { [5] = 6, [1] = 2 } };
static struct arr *ps = &nums;
static const char *pd = hello.data + 1;
int main(void) {
  printf("%s %s %u %u\n", hello.data, world.data, hello.sz, world.sz);
  long s = 0;
  for (long i = 0; i < ps->n; i++) s += ps->v[i];
  for (long i = 0; i < sparse.n; i++) s += sparse.v[i] * 100;
  printf("%ld %s %zu\n", s, pd, strlen(world.data));
  hello.data[0] = 'j';
  printf("%s %zu\n", hello.data, sizeof hello);
  return 0;
}
