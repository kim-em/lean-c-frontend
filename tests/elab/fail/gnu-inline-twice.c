/* expect: decl.redefinition at 4:47 count 1 */
/* Only a definition that emits the symbol may follow a gnu_inline body. */
extern inline __attribute__((gnu_inline)) int f(void) { return 1; }
extern inline __attribute__((gnu_inline)) int f(void) { return 2; }
