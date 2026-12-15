/* expect: profile.mode at 3:22 */
/* An integer mode that changes the type: a 64-bit integer, a long. */
int x __attribute__((mode(DI)));
long f(void) { return x; }
