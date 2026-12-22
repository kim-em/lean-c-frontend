/* expect: attr.ignored */
/* gcc: 'assume' attribute ignored */
/* On a label, GCC 14 types `assume`'s argument and ignores the attribute
   (#520). */
int f(int x) {
  if (x) goto lab;
lab: __attribute__((assume(x > 0)));
  return x;
}
