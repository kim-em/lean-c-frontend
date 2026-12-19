/* expect: cpp.line */
/* gcc: hex escape sequence out of range */
/* The escapes of a #line file name (lean-c-frontend#345): a hexadecimal
   escape has any number of digits, and one above 0xFF keeps its low eight
   bits, with a warning, as in GCC: the name is aAB.c. */
#line 10 "a\x141\x0042.c"
_Static_assert(sizeof __FILE__ == 6, "the name is aAB.c");
_Static_assert(__LINE__ == 11, "the line is 11");
int x;
