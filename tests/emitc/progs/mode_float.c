/* The floating modes SF and DF give float and double (as libgcc spells
   its types), from any real floating type. */
#include <stdio.h>
typedef float SFtype __attribute__((mode(SF)));
typedef long double DFtype __attribute__((mode(DF)));
typedef double SFd __attribute__((__mode__(__SF__)));
typedef int TItype __attribute__((mode(TI)));
typedef unsigned UTItype __attribute__((mode(TI)));
static SFtype third(SFtype x) { return x / 3; }
int main(void) {
  DFtype d = 1.0 / 3;
  SFd f = (SFd)d;
  UTItype big = (UTItype)1 << 100;
  TItype neg = -(TItype)big;
  printf("%zu %zu %zu %.9g %.17g %.9g %d %d\n", sizeof(SFtype), sizeof(DFtype), sizeof(SFd), (double)f,
         (double)d, (double)third(1.0f), (int)(big >> 98), neg < 0);
  return 0;
}
