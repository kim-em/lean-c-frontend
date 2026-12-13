/* expect: unsupported.atomic-object */
unsigned __int128 x;
unsigned __int128 f(void) { return __atomic_fetch_add(&x, 1, __ATOMIC_RELAXED); }
