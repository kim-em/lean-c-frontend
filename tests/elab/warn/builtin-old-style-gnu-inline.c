/* expect: decl.builtin-mismatch */
/* gcc: number of arguments doesn't match built-in prototype */
/* A definition that replaces a gnu_inline old-style definition of abs,
   whose parameters GCC 14 forgets, has its own type, int (int) (#389
   review). */
extern inline __attribute__((gnu_inline)) int abs() { return 0; }
int abs(int x) { return x; }
int g(void) { return abs(0); }
