/* GNU attributes after a parameter's declarator (issues #108, #118), as
   GCC accepts them: in prototypes and definitions, several of them, with
   attributes before the declarator too, and after abstract declarators. */
int f(int p __attribute__((unused)));
int g(int p __attribute__((unused))) { return 0; }
int h(int a __attribute__((unused)), int b __attribute__((unused)) __attribute__((__unused__)), ...);
int k(int __attribute__((unused)) p __attribute__((unused, unused)));
int k2(__attribute__((unused)) int *p __attribute__((unused)), const char *q[] __attribute__((unused)));
int ab(int (*)(int) __attribute__((unused)), int * __attribute__((unused)), int [3] __attribute__((unused)));
int fp(int (*cb)(int x __attribute__((unused))) __attribute__((unused)));
int d(int p __attribute__((unused)), int q __attribute__((unused))) { return p + q; }
