/* expect: profile.long-double plain=unsupported.long-double at 4:43 */
#include <stdlib.h>
/* strtold is declared in a system header, and its value is used here. */
int f(const char *s) { return (int)strtold(s, 0) != 0; }
