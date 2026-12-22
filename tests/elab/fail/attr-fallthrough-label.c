/* expect: stmt.undefined-label count 1 */
/* GCC 14: "label 'nolab' used but not defined", for a label address in
   the argument of the GNU fallthrough attribute (#544). */
int f(int x) {
  switch (x) { case 0: __attribute__((fallthrough(&&nolab))); default: ; }
  return x;
}
