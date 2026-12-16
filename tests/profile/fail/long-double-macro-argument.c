/* expect: profile.long-double at 7:22 */
/* The long double written in an argument of a system header's macro is
   the program's (<math.h>'s macros have no long double association of
   their own under the profile, #119). With the built-in preprocessor, its
   position is the macro's name. */
#include <math.h>
int a(void) { return isfinite(sizeof(long double)); }
