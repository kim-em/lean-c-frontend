/* lean-cfront: -std=c17 */
/* The program's macros used in a system header: GCC 14 reads the escapes
   of a literal where the macro is used, here with a system header's rules
   (an unknown escape is its character, and GNU escapes are allowed, #628). */
#define UQ "\q"
#define UE "\e"
#define CE '\e'
#include "escape-to-system-header.h"
int main(void) { return v[0] == 'q' && w[0] == 27 && c == 27 ? 0 : 1; }
