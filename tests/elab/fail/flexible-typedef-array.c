/* expect: decl.flexible-array-element -std=c17 */
struct S { int x; int a[]; };
typedef struct S A[2];
