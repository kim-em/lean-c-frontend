/* GCC's integer types of bit-field widths (the types of bit-field values
   narrower than their declared types) as types of objects, declared through
   __typeof__ of such a value: their sizes, alignments, stores and
   arithmetic, a switch on one wider than 64 bits, a statement expression
   that frees a variable length array, and sizeof and __alignof__ of
   bit-field values. */
#include <stdio.h>
struct S { unsigned long x : 40; long y : 33; int g : 5; unsigned u : 12; long h : 16;
           unsigned __int128 w : 70; } s = { 0xffffffffffUL, -1, -3, 4095, -2, 0 };
#define U40 __typeof__(s.x + 0)
#define S33 __typeof__(s.y + 0)
#define S5 __typeof__((0, s.g))
#define U12 __typeof__((0, s.u))
#define U70 __typeof__(s.w + 0)
#define T(e) _Generic((e), int: "int", unsigned: "unsigned", long: "long", unsigned long: "ulong", \
  short: "short", default: "other")
U40 g40 = 0x1ffffffffffUL;
S5 g5 = 15;
static U12 arr[3] = { 1, 4097, 0xfff };
struct M { S5 a; U12 b; U40 c; S33 d; } mm = { -1, 4096 + 7, 5, -5 };
static U40 add(U40 a, U40 b) { return a + b; }
static int sw(U70 v) {
  switch (v) {
  case ((U70)1 << 69) + 1: return 1;
  case 3: return 2;
  default: return 0;
  }
}
static unsigned long vla(int n) {
  return ({ int a[n]; a[0] = n; s.x; }) == -1;
}
static unsigned long vla2(int n) {
  return ({ int a[n]; a[0] = n; s.x + 0; }) + 1;
}
static int vla3(int n) {
  return ({ int a[n]; a[0] = n; (0, s.g); }) - 4;
}
int main(void) {
  U40 a = s.x;
  printf("%s %s %zu %zu %zu %zu\n", T(a), T(a + 1), sizeof a, _Alignof(U40), sizeof(S5), _Alignof(U12));
  printf("%lu %lu %d %lu\n", (unsigned long)(a + 1), (unsigned long)g40, a == -1, (unsigned long)add(a, 2));
  S5 b = g5; b = b + 1;
  printf("%d %s %s %d\n", b, T(b), T(b + 0), (int)(S5)31);
  printf("%u %u %u %zu\n", (unsigned)arr[0], (unsigned)arr[1], (unsigned)arr[2], sizeof arr);
  printf("%d %u %lu %ld %zu\n", mm.a, (unsigned)mm.b, (unsigned long)mm.c, (long)mm.d, sizeof mm);
  S33 d = 0x7fffffff; d = d * 2;
  printf("%ld %s\n", (long)d, T(d));
  U40 *p = &a; *p = 7; ++*p; a -= 9;
  printf("%lu\n", (unsigned long)a);
  printf("%d %d %d\n", sw(((U70)1 << 69) + 1), sw(3), sw(((U70)1 << 69) + 3));
  printf("%lu %lu %d\n", vla(2), vla2(2), vla3(2));
  printf("%zu %zu %zu %zu %zu\n", sizeof((0, s.g)), __alignof__((0, s.u)), sizeof((0, s.x)),
         sizeof((s.h = 1)), sizeof((0, s.w)));
  __auto_type e = s.x + 0;
  __auto_type f = (0, s.g);
  printf("%s %zu %s %zu\n", T(e), sizeof e, T(f), sizeof f);
  printf("%lu\n", (unsigned long)(U40)0x123456789abcdefUL);
  return (int)(g40 & 7);
}
