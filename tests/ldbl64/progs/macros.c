/* <float.h>'s long double macros and the predefined ones. */
#include <float.h>
#include <stdio.h>
int main(void) {
  printf("%d %d %d %d %d\n", LDBL_MANT_DIG, LDBL_DIG, LDBL_MIN_EXP, LDBL_MAX_EXP, LDBL_DECIMAL_DIG);
  printf("%a %a %a %a\n", (double)LDBL_MAX, (double)LDBL_MIN, (double)LDBL_EPSILON,
         (double)LDBL_TRUE_MIN);
  printf("%d %d %d\n", DECIMAL_DIG, __SIZEOF_LONG_DOUBLE__, __LONG_DOUBLE_64__);
  printf("%d %d\n", LDBL_MAX == DBL_MAX, LDBL_EPSILON == DBL_EPSILON);
  return 0;
}
