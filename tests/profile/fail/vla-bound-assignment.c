/* expect: profile.vla at 5:16 */
/* The --emit=c form of a bound of a variable length array. */
int f(int n) {
  unsigned long __vla_bound0;
  __vla_bound0 = n;
  return 0;
}
