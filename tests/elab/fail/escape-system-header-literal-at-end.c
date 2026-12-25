/* expect: lex.bad-escape -std=c17 at 6:1 count 1 */
/* A string literal at the end of a system header, followed by a token of
   the program: its escapes are read with the program's rules, as GCC 14
   reads them, where it reports them, at that token (#634). */
#include "escape-system-header-literal-at-end.h"
;
int main(void) { return s[0]; }
