/* In the primary source file `__has_include_next` is `__has_include`, as
   `#include_next` is `#include` there: it finds a quoted header in the
   file's own directory, and GCC gives no warning (lean-c-frontend#594). */
#if __has_include_next("cpp-has-include-next-main.h")
#include "cpp-has-include-next-main.h"
#else
#error "__has_include_next does not search the primary file's directory"
#endif
int *p = &beside;
