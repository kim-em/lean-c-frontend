/* expect: profile.atomics plain=unsupported.atomic-sync-args at 3:44 */
/* GCC accepts (and ignores) the extra arguments; the frontend does not. */
int f(int *p) { return __sync_fetch_and_add(p, 1, p); }
