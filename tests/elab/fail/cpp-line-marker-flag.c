/* expect: cpp.line at 4:13 */
/* A line marker's flags are 1 or 2, then 3, then 4 (after 3 only), as GCC
   reads them (#538): flag 1 after flag 3 is an error. */
# 5 "x.c" 3 1
int x;
