/* lean-cfront: -std=c23 */
/* A read of a `constexpr` object that typing folds to its value keeps
   the name read (#508). */
constexpr int K = 3;
int a[K];
int f(void) { return K + a[0]; }
