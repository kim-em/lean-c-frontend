/* expect: profile.long-double */
/* A header of the program after #pragma GCC system_header is not a system
   header for the profile (it is not one by its include context): the long
   double it writes is rejected. */
#include "long-double-pragma-header.h"
