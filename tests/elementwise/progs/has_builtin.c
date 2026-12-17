/* __has_builtin is 1 for Clang's elementwise builtins with the option that
   accepts them (both preprocessors give the same answer), and a header that
   tests for them, as lean.h does, takes the builtins rather than its
   <math.h> fallbacks. */
#include <stdio.h>
#if !__has_builtin(__builtin_elementwise_minimum) || !__has_builtin(__builtin_elementwise_maximum) || \
    !__has_builtin(__builtin_elementwise_minimumnum) || !__has_builtin(__builtin_elementwise_maximumnum)
#error "the elementwise builtins are not available"
#endif

#if __has_builtin(__builtin_elementwise_minimum)
static double fmin_(double a, double b) { return __builtin_elementwise_minimum(a, b); }
#else
#include <math.h>
static double fmin_(double a, double b) { return fmin(a, b); }
#endif

/* The answers, in #if (where both preprocessors give the tokens of the
   main file). */
#if __has_builtin(__builtin_elementwise_minimum)
#define H1 1
#endif
#if __has_builtin(__builtin_elementwise_maximum)
#define H2 1
#endif
#if __has_builtin(__builtin_elementwise_minimumnum)
#define H3 1
#endif
#if __has_builtin(__builtin_elementwise_maximumnum)
#define H4 1
#endif

int main(void) {
  printf("%d%d%d%d %g\n", H1, H2, H3, H4, fmin_(-0.0, 0.0));
  return 0;
}
