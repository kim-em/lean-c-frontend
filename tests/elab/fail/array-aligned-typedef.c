/* expect: decl.array-alignment at 4:4 */
/* An array element more aligned than its size (GCC rejects it). */
typedef int T __attribute__((aligned(16)));
T a[2];
