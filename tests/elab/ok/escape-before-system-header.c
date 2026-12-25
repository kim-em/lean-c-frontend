/* lean-cfront: -std=c17 */
/* A string literal of the program followed by a token of a system header:
   GCC 14 reads its escapes where it would report them, at that token, so
   with a system header's rules (an unknown escape is its character, #634). */
const char *s = "\q"
#include "escape-before-system-header.h"
int main(void) { return s[0] == 'q' ? 0 : 1; }
