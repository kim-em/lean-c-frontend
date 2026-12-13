/* va_start and va_end operands that create objects when printed (a
   statement expression initialising a character array): each is printed
   once, so no generated object is left unused. */
#include <stdarg.h>
#include <stdio.h>
static int first(int n, ...) {
  va_list ap;
  va_start(*({ char s[] = "x"; (void)s; &ap; }), n);
  int r = va_arg(ap, int);
  va_end(*({ char t[] = "y"; (void)t; &ap; }));
  return r + n;
}
int main(void) { printf("%d\n", first(1, 41)); return 0; }
