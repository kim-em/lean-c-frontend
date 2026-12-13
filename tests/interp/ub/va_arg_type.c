/* expect-ub: va-arg */
#include <stdio.h>
#include <stdarg.h>
static double first(int n, ...) { va_list ap; va_start(ap, n); double d = va_arg(ap, double); va_end(ap); return d; }
int main(void) { printf("%f\n", first(1, 42)); return 0; }
