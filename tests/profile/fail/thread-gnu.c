/* expect: profile.thread-local at 2:8 */
static __thread int x;
int *f(void) { return &x; }
