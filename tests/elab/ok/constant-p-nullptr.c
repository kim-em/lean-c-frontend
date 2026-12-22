/* lean-cfront: -std=gnu23 */ /* gcc-since: 14, emitc-needs-gcc: 14 */
/* __builtin_constant_p of comparisons with nullptr and of named constant
   null pointers (#382): nullptr itself is a null pointer constant, but
   another expression of type nullptr_t is not known to be one, and a call
   is evaluated. */
#define K(e, v) _Static_assert(__builtin_constant_p(e) == (v), #e)
int x, y;
typeof(nullptr) get(void);
constexpr int *cp0 = 0;
K(&x == nullptr, 1);
K(nullptr == nullptr, 1);
K(!nullptr, 1);
K((void *)0 == nullptr, 1);
K(get() == nullptr, 0);
K(cp0 == 0, 1);
K(cp0 ? (double)x : 1.0, 1);
K(cp0 == &x, 1);
int f(void) {
  typeof(nullptr) np = nullptr;
  (void)np;
  K(np == nullptr, 0);
  K((int *)np == 0, 1);
  return 0;
}
