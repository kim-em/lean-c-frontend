/* expect: decl.array-alignment count 5 */
/* Every array of an over-aligned element is rejected, as in GCC: in a
   typedef, a type name, a parameter, a flexible array member and a
   variable length array. */
typedef int T __attribute__((aligned(16)));
typedef T TA[2];
int s = sizeof(T[2]);
void f(T p[]);
struct F { int n; T t[]; };
void g(int n) { T v[n]; }
