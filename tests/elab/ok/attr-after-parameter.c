/* GNU attributes after a parameter's declarator (issues #108, #118) are
   the parameter's, as before it: `mode` is honoured (before the parameter's
   adjustment), `unused` accepted. Checked against GCC 11 and 15 with
   _Generic. */
int f(int p __attribute__((unused)));
int g(int p __attribute__((unused))) { return p; }
int h(int a __attribute__((unused)), int b __attribute__((unused)) __attribute__((unused)), ...);
int k(int __attribute__((unused)) p __attribute__((unused)));
int ab(int (*)(int) __attribute__((unused)), int [3] __attribute__((unused)));
float m(double x __attribute__((mode(SF))));
_Static_assert(_Generic(&m, float (*)(float): 1, default: 0), "mode SF after the declarator");
int m2(int x __attribute__((unused)) __attribute__((mode(HI))), int (*fp)(int y __attribute__((mode(QI)))));
_Static_assert(_Generic(&m2, int (*)(short, int (*)(signed char)): 1, default: 0), "mode HI and QI");
int m3(int __attribute__((unused)) x __attribute__((__mode__(__DI__))));
_Static_assert(_Generic(&m3, int (*)(long): 1, default: 0), "mode DI with attributes before");
/* In a definition, the body sees the parameter's type. */
int m4(unsigned u __attribute__((mode(QI)))) {
  _Static_assert(sizeof u == 1, "the body sees an unsigned char");
  return sizeof u;
}
_Static_assert(_Generic(&m4, int (*)(unsigned char): 1, default: 0), "definition");
/* `section` after the parameter list is the function's, not the last
   parameter's; and a static object in the body may have one. */
int sec(int p __attribute__((unused))) __attribute__((section(".text.lcf")));
int sec(int p) {
  static int sv __attribute__((section(".data.lcf"))) = 1;
  return p + sv;
}
