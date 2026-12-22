/* expect: decl.implicit-function count 1 */
/* GCC 14: "implicit declaration of function 'g'", in the argument of the
   GNU fallthrough attribute (#544). */
int f(int x) {
  switch (x) { case 0: __attribute__((fallthrough(g()))); default: ; }
  return x;
}
