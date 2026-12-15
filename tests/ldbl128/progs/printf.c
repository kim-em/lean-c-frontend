/* printf's long double conversions (%Lf, %Le, %Lg, %La). */
#include <stdio.h>
int main(void) {
  long double x = 1.0L / 3, y = -1e300L * 1e300L, z = 0.1L;
  printf("%Lf %Le %Lg %La\n", x, x, x, z);
  printf("%.30Lf %.25Le %.20Lg\n", x, y, z);
  printf("%Lf %Lg %La\n", -0.0L, 1e4000L, 1.0L);
  return 0;
}
