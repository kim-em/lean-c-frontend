/* <math.h>'s classification and comparison macros on float and double
   values elaborate under --reject=all: the long double type they spell (a
   _Generic association) comes from a system header's macro, though its
   position is in this file (#119). */
#include <math.h>
int f(float x, double y) {
  return fpclassify(x) + isfinite(y) + isinf(x) + isnan(y) + isnormal(x) +
    signbit(y) + isgreater(x, y) + isgreaterequal(y, x) + isless(x, 1) +
    islessequal(2, y) + islessgreater(x, y) + isunordered(y, y);
}
int main(void) { return f(1.0f, 2.0) + !isfinite(1.0) + signbit(2.0f) + isless(1, 2.0); }
