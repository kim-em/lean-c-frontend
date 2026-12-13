/* expect: decl.alias-definition -std=gnu17 */
int t1 = 1;
int a __attribute__((alias("t1")));
