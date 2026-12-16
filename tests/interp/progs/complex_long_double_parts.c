/* The parts of long double _Complex objects (milestone 15): __real__ and
   __imag__ are long double lvalues, written and read, in static,
   automatic and allocated storage; the complex values themselves are not
   supported. */
#include <stdio.h>
#include <stdlib.h>
long double _Complex g;
int main(void) {
  long double _Complex z;
  __real__ z = 1.5L;
  __imag__ z = -2.25L;
  __real__ g = __imag__ z * 2;
  __imag__ g = __real__ z / 3;
  long double _Complex *p = malloc(sizeof *p);
  if (!p) return 1;
  __real__ *p = 0.1L;
  __imag__ *p = __real__ *p + 1;
  printf("%Lg %Lg %Lg %Lg %Lg %Lg\n", __real__ z, __imag__ z, __real__ g, __imag__ g,
         __real__ *p, __imag__ *p);
  printf("%d %d\n", (int)sizeof z, (int)_Alignof(long double _Complex));
  free(p);
  return 0;
}
