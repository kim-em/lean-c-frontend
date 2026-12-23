/* expect: cpp.line */
/* gcc: linemarker ignored due to incorrect nesting */
/* An #include that enters no file, because #pragma once or an include
   guard skips it, as the last line of a header after a line marker with
   flag 2 returned past its includer (#571): the end of the header goes on
   at the line after that #include, as after one that enters a file, with or
   without a final new-line, as GCC 14 and 15 count it. Each header after
   the first enters a presumed file and returns past it, as the includer's
   chain is then empty (to the presumed includer by its empty name, which
   names it whatever path the file was given by). tests/cpp/agree.sh checks that both preprocessors
   put every token of this file at the same presumed file and line. */
# 1 "renamed.c"
# 7 "nowhere.c" 2
#include "cpp-line-marker-skipped-once.h"
#include "cpp-line-marker-skipped-a.h"
_Static_assert(__LINE__ == 76, "the line after a.h's last #include");
_Static_assert(__INCLUDE_LEVEL__ == 4294967295, "a return below 0");
int after_a;
#include "cpp-line-marker-skipped-b.h"
_Static_assert(__LINE__ == 76, "the line after b.h's last #include, without a new-line");
int after_b;
#include "cpp-line-marker-skipped-c.h"
_Static_assert(__LINE__ == 77, "the line after c.h's last #include and its comment");
int after_c;
#include "cpp-line-marker-skipped-d.h"
_Static_assert(__LINE__ == 76, "the line after d.h's last #include, in CR LF");
int last;
