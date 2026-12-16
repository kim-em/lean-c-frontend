/* expect: const.overflow */
/* gcc: integer overflow in expression */
/* The program's file expands a system header's macro (`true`) but is not
   a system header, so its warnings are kept (#71). */
#include <stdbool.h>
bool b = true;
int z = 2147483647 + 1;
