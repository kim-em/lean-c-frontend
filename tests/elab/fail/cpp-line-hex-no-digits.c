/* expect: cpp.line count 1 */
/* \x without a hexadecimal digit in a #line file name is an error, as in
   GCC (lean-c-frontend#345). */
#line 10 "a\xg.c"
int x;
