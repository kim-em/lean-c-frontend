/* expect: expr.builtin-args */
__extension__ typedef unsigned __int128 u128;
int f(u128 a, const u128 *r) { return __builtin_add_overflow(a, a, r); }
