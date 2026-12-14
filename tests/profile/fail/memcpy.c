/* expect: profile.memcpy at 3:26 */
void f(void *d, const void *s, unsigned long n) {
  __builtin_memcpy(d, s, n);
}
