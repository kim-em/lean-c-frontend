/* A header that marks itself as a system header, with a GNU escape in a
   macro: tests/elab/fail/escape-from-system-macro-c17.c. */
#pragma GCC system_header
#define ESC "\e[0m"
