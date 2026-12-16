/* A header of the program (included with quotes) that marks itself as a
   system header: tests/profile/fail/long-double-pragma-header.c. */
#pragma GCC system_header
char a[sizeof(long double)];
