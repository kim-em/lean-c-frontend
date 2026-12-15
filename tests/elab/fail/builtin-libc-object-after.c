/* expect: decl.conflicting-types gcc=-Werror=builtin-declaration-mismatch */
/* An object named as a libc builtin's function, after the builtin's call. */
unsigned long f(const char *s) { return __builtin_strlen(s); }
int strlen;
