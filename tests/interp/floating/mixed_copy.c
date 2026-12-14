/* expect-floating: forced */
/* Mixed real and complex arithmetic computes only some parts: a NaN part
   copied (or exactly negated) from the complex operand is not a free
   result, in static folding and at run time. */
static double _Complex s1 = __builtin_complex(1.0, __builtin_nan("")) + 2.0;
static double _Complex s2 = 2.0 - __builtin_complex(1.0, __builtin_nan(""));
int main(void) {
  volatile double two = 2.0;
  double _Complex z = __builtin_complex(1.0, __builtin_nan(""));
  double _Complex a = z + two, b = two - z, c = z - two;
  return (__real__ a != 3.0) + (__real__ b != 1.0) + (__real__ c != -1.0) +
         (__real__ s1 != 3.0) + (__real__ s2 != 1.0);
}
