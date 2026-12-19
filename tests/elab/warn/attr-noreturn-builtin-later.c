/* expect: attr.ignored */
/* gcc: ignoring attribute 'noreturn' in declaration of a built-in function 'strlen' because it conflicts with attribute 'pure' */
/* GCC's built-in strlen is pure, and stays so after a declaration of its
   type (#379). */
#include <string.h>
__attribute__((noreturn)) size_t strlen(const char *);
