/* `mode` on a parameter gives its type before the adjustment, as GCC does:
   `double __attribute__((mode(SF))) x` is a `float` parameter, which
   changes the prototype and how the argument is passed. */
#include <stdio.h>
float g(double __attribute__((mode(SF))) x) { return x; }
double h(__attribute__((mode(DF))) float y) { return y; }
int k(int __attribute__((mode(QI))) c) { return c; }
int main(void) {
  printf("%d %d %d\n", _Generic(&g, float (*)(float): 1, default: 0),
         _Generic(&h, double (*)(double): 1, default: 0),
         _Generic(&k, int (*)(signed char): 1, default: 0));
  printf("%g %g %d\n", g(0.1), h(0.25f), k(300));
  return 0;
}
