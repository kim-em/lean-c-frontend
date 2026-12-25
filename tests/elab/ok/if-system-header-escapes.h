/* A header that marks itself as a system header, with GNU extensions and an
   unknown escape in #if: tests/elab/ok/if-system-header-escapes.c. (GCC
   14's delimited escapes there are in the unit tests, tests/LeanCFrontendTests/Cpp.lean:
   GCC before 14 rejects them.) */
#pragma GCC system_header
#if '\q' == 'q'
static int x = 0;
#endif
#if '\e' == 27 && 0b1
static int y = 0;
#endif
#line 7 "if-system-header-escapes\e.h"
static int z = 0;
