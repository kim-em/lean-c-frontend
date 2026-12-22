/* expect: expr.undeclared -std=c23 at 7:26 count 1 */
/* C23's va_start ignores its arguments after the first, but GCC 14 types
   them (and discards their declarations): an undeclared name there is an
   error, which the frontend accepted while it did not type them (#514). */
int f(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, missing);
  int r = __builtin_va_arg(ap, int);
  __builtin_va_end(ap);
  return r + n;
}
