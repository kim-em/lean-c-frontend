/* expect: conv.pointer-to-int at 6:29 */
/* An array object as a GNU range's initialiser of arrays: brace elision,
   so `b` initialises the first `int` of each element, a pointer converted
   to an integer, as in GCC 14 (#349). */
int b[3];
int a[2][3] = { [0 ... 1] = b };
