/* static, extern and inline functions; extern objects. */
#include <stdio.h>
#include <stdlib.h>
static inline int sq(int x) { return x * x; }
inline int cube(int x) { return x * x * x; }
extern int cube(int);
extern inline int twice(int x) { return 2 * x; }
static int helper(void);
int uses(void) { return helper() + sq(3) + cube(2) + twice(5); }
static int helper(void) { return 1; }
extern int shared;
int shared = 9;
static int priv = 3;
int tentative;
int tentative;
__attribute__((noinline)) int noin(int v) { return v + 1; }
__attribute__((always_inline)) static inline int ai(int v) { return v - 1; }
_Noreturn void die(int c);
void die(int c) { fflush(stdout); exit(c); }
int main(void) {
  printf("%d %d %d %d %d\n", uses(), shared, priv, tentative, noin(ai(4)));
  die(uses() % 50);
}
