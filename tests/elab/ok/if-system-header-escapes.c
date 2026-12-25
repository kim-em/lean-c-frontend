/* lean-cfront: -std=c17 */
/* In a system header, #if reads a character constant with a system
   header's rules: an unknown escape is its character, and GNU extensions
   are allowed in an ISO dialect, as in GCC 14 (#626). */
#include "if-system-header-escapes.h"
int main(void) { return x + y + z; }
