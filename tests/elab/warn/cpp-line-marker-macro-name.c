/* expect: cpp.line */
/* gcc: linemarker ignored due to incorrect nesting */
/* A line marker's file name is the first token of the replacement of what
   follows its number, a function-like macro's invocation read whole (#557),
   and __INCLUDE_LEVEL__ is the depth of the chain of presumed includers that
   line markers with flags 1 and 2 change (#558). tests/cpp/agree.sh checks
   that both preprocessors put every token of this file at the same presumed
   file and line. */
#define ENTERED() "entered.h"
#define NAME(f) f
# 1 "renamed.c"
int before;
_Static_assert(__INCLUDE_LEVEL__ == 0, "the main file");
# 40 ENTERED() 1
int in_entered;
_Static_assert(__LINE__ == 41, "the line after the marker");
_Static_assert(__INCLUDE_LEVEL__ == 1, "an entered file");
# 7 NAME("nowhere.c") 2
int still_in_entered;
_Static_assert(__INCLUDE_LEVEL__ == 1, "an ignored return");
# 9 NAME("renamed.c") 2 3
int back_in_renamed;
_Static_assert(__LINE__ == 10, "the line the return names");
_Static_assert(__INCLUDE_LEVEL__ == 0, "a return");
/* A file that returns past its includer, at the end of a last line that has
   a splice: the includer goes on at the line after it (#556), and
   __INCLUDE_LEVEL__ counts its end as a return too, written below 0 as an
   unsigned int, as GCC does (#558). */
#include "cpp-line-marker-splice-end.h"
_Static_assert(__LINE__ == 52, "the line after the header's last line");
_Static_assert(__INCLUDE_LEVEL__ == 4294967295, "a return below 0");
