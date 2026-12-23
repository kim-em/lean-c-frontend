/* GNU __alignof__ of an indirection through a cast of a pointer addition
   whose offset GCC folds to a comma expression, moving its side effects
   out of the addition (#555): a mask with 0, a product by 0 and an
   assignment of a constant, by the types of the operands and the
   conversions above them (C17 6.3.1.8, 6.5.10), for `long *p`. GCC
   converts the offset to the unsigned type as wide as a pointer and
   multiplies it by the size of the target, folding as it goes: `a & 0`
   and `x = 0` are moved out by a conversion that changes their type (a
   cast, a promotion, or that one), but not by one to `_Bool`, and are
   kept where the offset already has that type, `p + ((unsigned long){0}
   & 0)` and `p + (ul = 0)` 8 (2 for `short *sp`), where the signed control
   `p + ((long){0} & 0)` is 1; `a * 0` is moved out by a conversion to a
   narrower type or to `_Bool`, or by the product in a type at least as
   wide as a pointer (`p + (l++ * 0)` is 1, `p + i++ * 0` 8). Other
   operators over these keep them where the frontend follows GCC: `|`, `~`
   and `&&`, and any in a type narrower than a pointer. GCC 14 and 15, on
   both targets. The operands are not evaluated. */
#include <stdio.h>
#include <stddef.h>
typedef unsigned long UL;
typedef const unsigned long CUL;
long x[4], *p = x;
short *sp;
int *ip;
int i;
unsigned u;
long l;
unsigned long ul;
unsigned long long ull;
size_t sz;
#define P(e) printf("%-56s %zu\n", #e, __alignof__(e))
static void vla(int n) {
  char v[n];
  P(*(char *)(p + (sizeof(v) & 0))); P(*(char *)(p + (sizeof(v) * 0)));
}
int main(void) {
  P(*(char *)(p + ((unsigned long){0} & 0)));
  P(*(char *)(p + ((unsigned long long){0} & 0)));
  P(*(char *)(p + ((size_t){0} & 0))); P(*(char *)(p + ((UL){0} & 0)));
  P(*(char *)(p + ((CUL){0} & 0)));
  P(*(char *)(p + ((volatile unsigned long){0} & 0)));
  P(*(char *)(p + ((long){0} & 0UL)));
  P(*(char *)(p + ((unsigned long){0} & 0LL)));
  P(*(char *)(p + ((unsigned long){0} & (char)0)));
  P(*(char *)(p - ((unsigned long){0} & 0)));
  P(*(char *)(((unsigned long){0} & 0) + p));
  P(*(short *)(p + ((unsigned long){0} & 0)));
  P(((char *)(p + ((unsigned long){0} & 0)))[0]);
  P(*(char *)&(p[((unsigned long){0} & 0)]));
  P(*(char *)(sp + ((unsigned long){0} & 0)));
  P(*(char *)(ip + ((unsigned long){0} & 0))); P(*(char *)(p + (ul++ & 0)));
  P(*(char *)(p + ((unsigned long){0} & 0) + 0));
  P(*(char *)(p + (((unsigned long){0} & 0) | 0)));
  P(*(char *)(p + ~((unsigned long){0} & 0)));
  P(*(char *)(p + (_Bool)((unsigned long){0} & 0)));
  P(*(char *)(p + ((long){0} & 0))); P(*(char *)(p + ((int){0} & 0)));
  P(*(char *)(p + ((unsigned){0} & 0)));
  P(*(char *)(p + ((long long){0} & 0)));
  P(*(char *)(p + ((__int128){0} & 0)));
  P(*(char *)(p + ((unsigned __int128){0} & 0)));
  P(*(char *)(p + ((int){0} & 0UL))); P(*(char *)(p + ((unsigned){0} & 0UL)));
  P(*(char *)(p + (long)((unsigned long){0} & 0)));
  P(*(char *)(p + (int)((unsigned long){0} & 0)));
  P(*(char *)(p + (unsigned long long)((unsigned long){0} & 0)));
  P(*(char *)(p + (unsigned long)((int){0} & 0)));
  P(*(char *)(p + (l++ & 0))); P(*(char *)(p + (i++ & 0)));
  P(*(char *)(p - ((long){0} & 0))); P(*(char *)(sp + ((long){0} & 0)));
  P(*(char *)(p + (_Bool)((long){0} & 0)));
  P(*(char *)(p + (long)(_Bool)((int){0} & 0))); P(*(char *)(p + (ul = 0)));
  P(*(char *)(p + (ul = 1))); P(*(char *)(p + (ull = 0)));
  P(*(char *)(p + (sz = 0))); P(*(char *)(p + (unsigned long long)(ul = 0)));
  P(*(char *)(p + (long)(ul = 0))); P(*(char *)(p + (l = 0)));
  P(*(char *)(p + (i = 0))); P(*(char *)(p + (u = 0)));
  P(*(char *)(p + (_Bool)(i = 0))); P(*(char *)(p + (_Bool)(l = 0)));
  P(*(char *)(p + (_Bool)(ul = 0))); P(*(char *)(p + ((l = 0) & 0)));
  P(*(char *)(p + ((long){0} * 0)));
  P(*(char *)(p + ((unsigned long){0} * 0)));
  P(*(char *)(p + (0 * (long){0}))); P(*(char *)(p + ((__int128){0} * 0)));
  P(*(char *)(p + (l++ * 0))); P(*(char *)(p + (ul++ * 0)));
  P(*(char *)(p + (i++ * 0UL))); P(*(char *)(p + ((int){0} * 0L)));
  P(*(char *)(sp + ((long){0} * 0))); P(*(char *)(p + ((int){0} * 0)));
  P(*(char *)(p + (i++ * 0))); P(*(char *)(p + ((i = 1) * 0)));
  P(*(char *)(p + (unsigned long)((int){0} * 0)));
  P(*(char *)(p + (unsigned)((int){0} * 0)));
  P(*(char *)(p + (long)(int)((int){0} * 0)));
  P(*(char *)(p + (char)((int){0} * 0))); P(*(char *)(p + (short)(i++ * 0)));
  P(*(char *)(p + (_Bool)((int){0} * 0)));
  P(*(char *)(p + (long)(char)((int){0} * 0)));
  P(*(char *)(p + (int)((long){0} * 0)));
  P(*(char *)(p + (unsigned __int128)((long){0} * 0)));
  P(*(char *)(p + ((int){0} & 0) * 2)); P(*(char *)(p + ((i = 0) * 2)));
  P(*(char *)(p + -(u = 0))); P(*(char *)(p + ~((long){0} & 0)));
  P(*(char *)(p + (((long){0} * 0) | 0))); P(*(char *)(p + ((l = 0) | 0)));
  P(*(char *)(p + ~(l++, (long)0))); P(*(char *)(p + ((l = 0) && 1)));
  P(*(char *)(p + ((int){0} & 1))); P(*(char *)(p + ((long){0} & 1)));
  P(*(char *)(p + (l++ | 0))); P(*(char *)(p + ((i++, 0) * 2)));
  P(*(char *)(p + (l++, 0L))); P(*(char *)(p + (ul++ ? 0UL : 0UL)));
  P(*(char *)(p + (unsigned long)(ul++, 0)));
  P(*(char *)(p + (_Bool)(ul++, 0))); P(*(char *)(p + ((int){0} % 1)));
  vla(3);
  printf("%d %u %ld %lu %llu %zu %ld\n", i, u, l, ul, ull, sz, (long)(p - x));
  return 0;
}
