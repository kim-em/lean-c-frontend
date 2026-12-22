/* expect: expr.undeclared at 5:56 count 1 */
/* GCC 14 types the arguments of the GNU fallthrough attribute, which it
   does not evaluate, then warns that it has them (#544). */
int f(int x) {
  switch (x) { case 0: x++; __attribute__((fallthrough(missing))); default: ; }
  return x;
}
