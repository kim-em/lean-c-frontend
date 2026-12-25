/* A header that marks itself as a system header, which uses the program's
   macros: tests/elab/ok/escape-to-system-header.c. */
#pragma GCC system_header
static const char *v = UQ;
static const char *w = UE;
static int c = CE;
