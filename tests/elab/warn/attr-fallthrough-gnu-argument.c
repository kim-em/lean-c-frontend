/* expect: attr.ignored */
/* gcc: 'fallthrough' attribute specified with a parameter */
/* GCC only warns about arguments to the GNU fallthrough (#376 review). */
int f(int x) {
  switch (x) {
  case 1:
    x++;
    __attribute__((fallthrough(1)));
  case 2:
    return x;
  }
  return 0;
}
