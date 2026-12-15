/* expect: profile.long-double at 3:28 */
int f(int x) {
  switch (x) { case sizeof(long double): return 1; }
  return 0;
}
