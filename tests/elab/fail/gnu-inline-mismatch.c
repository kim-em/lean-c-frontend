/* expect: decl.gnu-inline-mismatch -std=gnu17 */
extern inline __attribute__((gnu_inline)) int f(void);
extern inline int f(void) { return 0; }
