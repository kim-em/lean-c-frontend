/* expect: decl.weak-internal -std=gnu17 */
static int z;
extern int z __attribute__((weak));
