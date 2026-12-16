/* expect: profile.libc-builtin at 4:32 */
/* A checking builtin, as glibc's fortification wrappers call. */
char *copy(char *d, const char *s) {
  return __builtin___strcpy_chk(d, s, (unsigned long)-1);
}
