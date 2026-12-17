/* Other C names of a symbol (decision 39, GCC's assembler names). A
   declaration only that is inline keeps `inline`; an inline definition
   calling, through a public name, a function whose symbol is that of a
   static function names the public name (C11 6.7.4p3); a weak name read
   only in a called always_inline function makes the symbol weak, as GCC
   inlines the call at -O0. */
#include <stdio.h>
inline int g(void) __asm__("f");
int f(void) { return 1; }
int w(void) __asm__("a");
static int a(void) { return 2; }
inline int pub(void) { return w(); }
int pubx(void) __asm__("pub");
int pubx(void) { return 3; }
extern int wv __asm__("v") __attribute__((weak));
int v = 4;
inline __attribute__((always_inline)) int rv(void) { return wv; }
int main(void) {
  printf("%d %d %d %d\n", g(), a(), pub(), rv());
  return 0;
}
