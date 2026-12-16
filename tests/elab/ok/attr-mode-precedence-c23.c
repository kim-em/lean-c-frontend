/* lean-cfront: -std=gnu23 */
/* `mode` among C23 attributes (#135), in GCC's order: those after the
   type specifiers apply to the type, so first; then the declarator's, then
   those after it, then the specifiers'. Checked against GCC 15. */
int x1 [[gnu::mode(QI)]] __attribute__((mode(HI)));
static_assert(sizeof x1 == 2, "declarator, then after it");
int __attribute__((mode(HI))) x2 [[gnu::mode(QI)]];
static_assert(sizeof x2 == 2, "declarator, then specifiers");
[[gnu::mode(QI)]] int x3 [[gnu::mode(HI)]];
static_assert(sizeof x3 == 1, "before the declaration, as the specifiers");
int [[gnu::mode(QI)]] x4 [[gnu::mode(HI)]];
static_assert(sizeof x4 == 2, "the type's first");
int __attribute__((mode(HI))) [[gnu::mode(QI)]] x5;
static_assert(sizeof x5 == 2, "the type's, then the specifiers'");
int [[gnu::mode(HI)]] x6 __attribute__((mode(QI)));
static_assert(sizeof x6 == 1, "the type's, then after the declarator");
int f(int [[gnu::mode(HI)]] p [[gnu::mode(QI)]]);
static_assert(_Generic(&f, int (*)(signed char): 1, default: 0), "parameter");
