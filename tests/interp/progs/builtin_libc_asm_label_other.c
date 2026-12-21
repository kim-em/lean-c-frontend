/* #372: a static function named like a libc function, with an assembler
   label, and the C library's function called through a declaration with
   that function's symbol: the call is the library's, as in GCC 14, and so
   is the --emit=c output's. */
#include <stdio.h>
static unsigned long strlen(const char *) __asm__("mystrlen");
static unsigned long strlen(const char *s) { (void)s; return 97; }
unsigned long libc_len(const char *) __asm__("strlen");
int main(void) {
  const char *volatile p = "abc";
  printf("%lu %lu\n", libc_len(p), strlen(p));
  return 0;
}
