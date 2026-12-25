/* expect: cpp.line -std=c17 at 4:10 count 1 */
/* A GNU escape in a #line file name, in an ISO dialect: an error, as GCC
   14's -pedantic-errors (#626). */
#line 10 "a\x{41}.c"
int main(void) { return 0; }
