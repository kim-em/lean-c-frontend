/* An alias with static linkage and no initialiser; an alias of an alias. */
int t = 0;
static int a __attribute__((alias("t")));
extern int b __attribute__((alias("t")));
extern int c __attribute__((alias("b")));
