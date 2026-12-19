/* Kept conditions of static conditionals (#367) and weak symbols. A
   condition whose address only later declarations make undefined weak
   ones, nested in another condition (`(&g ? &h : 0) ? &x : 0`), is
   repaired bottom up, to the truth GCC folded it to. A condition on a
   function that a later definition makes weak is printed by --emit=c as
   its truth, since the output declares the function weak before the
   initialiser, where GCC would not take its address as constant. (Each
   symbol once: GCC 14 refuses a later weak declaration of a symbol two
   folded conditions name, as declared weak after being used.) */
#include <stdio.h>
int x, y;
extern int g, h, k;
int *p1 = (&g ? &h : 0) ? &x : 0;
int *p2 = ((int *)0 ? &y : &k) ? 0 : &y;
void f(void);
void f2(void);
int *p3 = f ? &x : 0;
int *p4 = (void *)f2 ? 0 : &y;
extern int g __attribute__((weak));
extern int h __attribute__((weak));
extern int k __attribute__((weak));
__attribute__((weak)) void f(void) {}
__attribute__((weak)) void f2(void) {}
int main(void) {
  printf("%d %d %d %d\n", p1 == &x, p2 == 0, p3 == &x, p4 == 0);
  return 0;
}
