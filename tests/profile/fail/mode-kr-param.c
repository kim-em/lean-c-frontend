/* expect: profile.mode at 3:31 */
/* A K&R parameter declaration's mode: x is a long, as in GCC. */
int f(x) int x __attribute__((mode(DI))); { return sizeof x; }
