/* expect: unsupported.non-utf8 at 3:20 count 1 */
/* A header with bytes that are not UTF-8 in a string literal
   (lean-c-frontend#264): refused in the header (non-utf8-header.h:3:20). */
#include "non-utf8-header.h"
_Static_assert(sizeof h == 3, "the bytes are kept");
