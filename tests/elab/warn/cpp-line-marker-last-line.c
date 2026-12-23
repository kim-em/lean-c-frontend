/* expect: cpp.line */
/* gcc: linemarker ignored due to incorrect nesting */
/* The return from an included file whose last line enters a file (#568):
   after a line marker with flag 1 as its last logical line, its includer
   goes on at that marker's line, as GCC 14 and 15 count it; after an
   #include as its last line, without a final new-line, at the line after
   it, as with the new-line. tests/cpp/agree.sh checks that both
   preprocessors put every token of this file at the same presumed file and
   line. */
# 1 "renamed.c"
# 7 "nowhere.c" 2
int before;
#include "cpp-line-marker-last-flag1.h"
_Static_assert(__LINE__ == 2, "the header's marker line");
_Static_assert(__INCLUDE_LEVEL__ == 1, "in the header");
int after_flag1;
# 20 "renamed.c" 2
int back_in_renamed;
_Static_assert(__LINE__ == 21, "the line the return names");
_Static_assert(__INCLUDE_LEVEL__ == 0, "a return");
#include "cpp-line-marker-last-include.h"
_Static_assert(__LINE__ == 76, "the line after the header's last #include");
_Static_assert(__INCLUDE_LEVEL__ == 4294967295, "a return below 0");
int last;
