/* expect: expr.register-address count 1 */
/* GCC 14: "address of register variable 'r' requested" in the argument of
   the GNU fallthrough attribute (#544). */
int f(void) {
  register int r = 0;
  switch (r) { case 0: __attribute__((fallthrough(&r))); default: ; }
  return r;
}
