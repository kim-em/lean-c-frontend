/* expect: const.not-constant ub */
/* ctz of 0 is undefined; GCC folds it. */
_Static_assert(__builtin_ctzll(0ull) == 64, "");
