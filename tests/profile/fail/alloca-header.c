/* expect: profile.alloca at 5:10 */
/* The alloca of glibc's <alloca.h>, a macro for __builtin_alloca (#365). */
#include <alloca.h>
char *f(unsigned long n) {
  return alloca(n);
}
