/* A system header that ends in a string literal with an unknown escape:
   tests/elab/fail/escape-system-header-literal-at-end.c. */
#pragma GCC system_header
const char *s = "\q"
