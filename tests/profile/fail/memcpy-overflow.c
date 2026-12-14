/* expect: profile.memcpy at 3:68 */
/* The size overflows, so it is not an integer constant expression. */
void f(void *d, const void *s) { __builtin_memcpy(d, s, 2147483647 + 1); }
