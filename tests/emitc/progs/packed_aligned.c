/* Packed and aligned structures, _Alignas, alignment attributes. */
#include <stdio.h>
#include <stddef.h>
struct __attribute__((packed)) pk { char c; int i; short s; };
struct al { char c; _Alignas(16) int i; char d; };
struct __attribute__((aligned(32))) big { int x; };
struct mem { char c; int i __attribute__((aligned(8))); };
struct ppk { char c; struct pk inner; long l; } __attribute__((packed));
_Alignas(64) static int aligned_global = 3;
int main(void) {
  struct pk p = { 'a', 0x01020304, 7 };
  printf("%zu %zu %zu\n", sizeof(struct pk), offsetof(struct pk, i), _Alignof(struct pk));
  printf("%zu %zu %zu\n", sizeof(struct al), offsetof(struct al, d), _Alignof(struct al));
  printf("%zu %zu\n", sizeof(struct big), _Alignof(struct big));
  printf("%zu %zu %zu\n", sizeof(struct mem), offsetof(struct mem, i), sizeof(struct ppk));
  printf("%d %x %d %d\n", p.c, p.i, p.s, ((unsigned long)&aligned_global % 64) == 0);
  _Alignas(32) char local[3] = { 1 };
  printf("%d %d\n", ((unsigned long)local % 32) == 0, local[0]);
  return (int)sizeof(struct al);
}
