/* expect: decl.gnu-inline-mismatch -std=gnu17 */
extern inline __attribute__((gnu_inline)) int f(void) { return 0; }
inline int f(void);
