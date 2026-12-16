/* emitc-target: x86_64-linux. x87 long double through printf's L conversions, as glibc prints them:
   %La (the leading digit holds the top four bits of the 64-bit
   significand), %Le, %Lf, %Lg, with precisions and flags. */
#include <float.h>
#include <stdio.h>
int main(void) {
  long double v[] = { 1.0L, 0.5L, 3.0L, 0.1L, -2.5L, LDBL_MAX, LDBL_MIN, LDBL_TRUE_MIN,
                      LDBL_MIN / 3, 0.0L, -0.0L, 1e-4940L, 1.0L / 3, 0x1.8p-3L, 0x1.3p-3L,
                      1e300L * 1e300L, 15.99L, 1.9999L, 123456789.125L, __builtin_infl() };
  for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++) {
    printf("%La|%.0La|%.3La|%#.0La|%LA|%.20La|%+La\n", v[i], v[i], v[i], v[i], v[i], v[i], v[i]);
    printf("%Le|%.0Le|%.25Le|%Lf|%.3Lf|%Lg|%.30Lg|%#Lg|%LG|%12.4Lg|%-12.2Le|\n", v[i], v[i], v[i],
           v[i], v[i], v[i], v[i], v[i], v[i], v[i], v[i]);
  }
  printf("%La %La\n", 0x8.8p-3L, 0x9.8p-3L);
  printf("%.0La %.0La %.1La\n", 0x8.8p-3L, 0x9.8p-3L, 0xf.f8p0L);
  printf("%Lf %.40Lf\n", 1e30L, 0.1L);
  printf("%010.3La|%-10La|% La\n", 1.0L, 2.0L, 3.0L);
  return 0;
}
