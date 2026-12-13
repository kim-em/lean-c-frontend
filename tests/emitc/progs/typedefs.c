/* Typedefs of every kind, expanded in the output. */
#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
typedef unsigned char byte;
typedef struct list { int v; struct list *next; } list_t;
typedef int arr3[3];
typedef int (*fn_t)(int);
typedef const char *str;
int inc(int x) { return x + 1; }
int main(void) {
  byte b = 255; b++;
  list_t n2 = { 2, NULL }, n1 = { 1, &n2 };
  arr3 a = { 7, 8, 9 };
  fn_t f = inc;
  str s = "typedef";
  int32_t i32 = -1; uint64_t u64 = UINT64_MAX; intptr_t ip = (intptr_t)&a; size_t sz = sizeof(arr3);
  ptrdiff_t pd = &a[2] - &a[0];
  printf("%d %d %d %d %s\n", b, n1.next->v, a[2], f(1), s);
  printf("%d %llu %d %zu %td\n", i32, (unsigned long long)u64, ip != 0, sz, pd);
  return f(a[0]);
}
