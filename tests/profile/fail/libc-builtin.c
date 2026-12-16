/* expect: profile.libc-builtin at 3:59 */
/* A libc string builtin: a call of strlen. */
unsigned long len(const char *s) { return __builtin_strlen(s); }
