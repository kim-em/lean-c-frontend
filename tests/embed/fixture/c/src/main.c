/* tests/embed: a file including headers from two roots (src, through its
   own directory, and inc), and using __FILE__. */
#include <a.h>
#include "local.h"
#if __has_include(<absent.h>)
#error "absent.h is not expected"
#endif
const char *main_file = __FILE__;
const char *base_file = __BASE_FILE__;
int a(int x) { return x + LOCAL; }
