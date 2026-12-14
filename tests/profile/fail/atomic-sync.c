/* expect: profile.atomics at 3:42 */
int x;
int f(void) { return __sync_fetch_and_add(&x, 1); }
