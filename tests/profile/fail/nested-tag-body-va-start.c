/* expect: profile.nested-tag-body -std=gnu23 at 6:27 count 1 */
/* C23 discards __builtin_va_start's second operand, with its declarations. */
enum { N = 2 };
int f(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, (enum { N = 3 }){0});
  __builtin_va_end(ap);
  return N + n;
}
