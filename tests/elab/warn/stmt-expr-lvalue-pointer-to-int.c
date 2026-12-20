/* expect: conv.pointer-to-int -fpermissive */
/* gcc: makes integer from pointer without a cast */
/* Assigning a pointer to the lvalue that a statement expression is
   (#392, as in GCC): the conversion of `x = p`. */
long f(int *p) { long x = 0; __extension__ ({ x; }) = p; return x; }
