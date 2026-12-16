/* expect: const.not-constant ub */
/* clz of 0 is undefined; GCC folds it. */
int f(int x) { switch (x) { case __builtin_clz(0u): return 1; } return 0; }
