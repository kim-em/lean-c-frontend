/* expect: profile.long-double at 6:1 */
/* A program's file that uses a system header's macro (NULL) is not a
   system header: its long double is rejected. */
#include <stddef.h>
void *p = NULL;
long double x;
