/* A header that marks itself as a system header, with GNU extensions and an
   unknown escape in #if: tests/elab/ok/if-system-header-escapes.c. */
#pragma GCC system_header
#if '\q' == 'q'
static int x = 0;
#endif
#if '\e' == 27 && '\x{41}' == 'A' && 0b1
static int y = 0;
#endif
#line 7 "if-system-header-escapes\x{2e}h"
static int z = 0;
