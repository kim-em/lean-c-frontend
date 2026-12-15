/* Found by musl (tests/realcode/musl.sh: timer_create.c, behind its
   exclusion, with SIGTIMER_SET). A selection or iteration statement whose
   controlling expression has a compound literal printed in place has a
   block of its own (C11 6.8.4p3, 6.8.5p5); printed in braces, it gained a
   block each time the output was printed again. */
#include <stdio.h>

static int calls;

static int first(const unsigned long *p) { return (int)p[0] - calls++; }

int main(void) {
  int n = 0;
  for (;;) {
    while (first((const unsigned long [1]){ 3 }) > 0)
      ;
    if (first((const unsigned long [2]){ 9, 1 }) < 0) break;
    n++;
  }
  switch (first((const unsigned long [1]){ 20 })) {
  case 14: n += 100; break;
  default: n += 1000; break;
  }
  do n++; while (first((const unsigned long [1]){ 17 }) > 0);
  if (n > 0) {
    while (first((const unsigned long [1]){ 0 }) > 0)
      ;
  }
  printf("%d %d\n", n, calls);
  return 0;
}
