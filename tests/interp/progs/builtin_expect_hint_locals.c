/* emitc-target: x86_64-linux. __builtin_expect (e, c) whose hint c writes
   an automatic object of its value e (#400): GCC for x86-64 evaluates c
   first, then e. GCC for AArch64 evaluates e first, but reads such an
   object at the call, after c, unless the function takes its address
   (anywhere), and before c if it does, so the frontend refuses these there
   (#538; tests/aarch64/roundtrip.sh leaves this program out). */
#include <stdio.h>
long k, *p;
int main(void) {
  long w = 7, r;
  r = __builtin_expect(w, (w = 9, 1L));
  printf("%ld %ld\n", r, w);
  w = 7;
  r = __builtin_expect(++w, (w = 20, 1L));
  printf("%ld %ld\n", r, w);
  w = 7;
  r = __builtin_expect((unsigned long)w, ({ w = 20; 1L; }));
  printf("%ld %ld\n", r, w);
  w = 7;
  r = __builtin_expect((k, w = 3), w++);
  printf("%ld %ld\n", r, w);
  long a = 7;
  r = __builtin_expect(a, (p = &a, *p = 9, 1L));
  printf("%ld %ld\n", r, a);
  return (int)(r + w + k);
}
