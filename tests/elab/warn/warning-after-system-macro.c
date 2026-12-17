/* expect: const.multichar */
/* gcc: multi-character character constant */
/* The program's file expands a system header's macro (`true`) but is not
   a system header, so its warnings are kept (#71): a multi-character
   constant, whose warning a system header would suppress. */
#include <stdbool.h>
bool b = true;
int c = 'ab';
