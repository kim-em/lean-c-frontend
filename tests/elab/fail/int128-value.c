/* expect: unsupported.int128 */
/* __int128 may appear in declarations only, like long double. */
extern __int128 g;
int f(void) { return g; }
