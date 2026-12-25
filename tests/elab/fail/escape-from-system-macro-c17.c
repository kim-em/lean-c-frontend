/* expect: lex.bad-escape -std=c17 at 6:20 count 1 */
/* A GNU escape in a string literal from a system header's macro, used in
   the program: GCC 14 reads the escapes of a literal where the macro is
   used (-pedantic-errors rejects it), at the token after the literal (#628). */
#include "escape-from-system-macro-c17.h"
const char *s = ESC;
int main(void) { return 0; }
