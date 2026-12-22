/* Another name of a symbol, named like a builtin, declared between two
   calls of the builtin (#477, Codex review): the first call is the
   builtin, the second a call through the pointer; the --emit=c output
   renames the declaration so that its first call stays the builtin. */
#include <stdio.h>
static unsigned short g(unsigned short x) { (void)x; return 40; }
unsigned short (*slot)(unsigned short) = g;
static int before(void) { volatile unsigned short v = 0x0102; return __builtin_bswap16(v); }
extern unsigned short (*__builtin_bswap16)(unsigned short) __asm__("slot");
static int after(void) { volatile unsigned short v = 0x0102; return __builtin_bswap16(v); }
int main(void) {
  printf("%d %d\n", before(), after());
  return 0;
}
