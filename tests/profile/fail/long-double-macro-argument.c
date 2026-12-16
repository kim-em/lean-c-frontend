/* expect: profile.long-double at 7:22 */
/* The long double written in an argument of a system header's macro is
   the program's, though the macro's own long double (a _Generic
   association of <math.h>) is not rejected. With the built-in
   preprocessor, its position is the macro's name. */
#include <math.h>
int a(void) { return isfinite(sizeof(long double)); }
