/* expect: profile.libc-builtin at 4:19 */
/* A libc memory builtin, as glibc's CPU_ZERO expands to. */
void clear(void *p, unsigned long n) {
  __builtin_memset(p, 0, n);
}
