/* A compound literal of array type initialises an array member of a
   static object as the list it has (a GNU extension) when its type,
   completed by its own initialiser, is the member's but for qualifiers,
   those of the elements included, as in GCC 14 (#444): its length must be
   the member's. Elsewhere (tests/elab/fail/compound-literal-array-*.c) it
   is elaborated as itself. */
struct S { int a[2]; };
struct C { const int a[2]; };
struct M { int a[2][2]; };
struct A { _Atomic int a[2]; };
__extension__ struct S s1 = { (const int[]){7, 8} };
__extension__ struct S s2 = { (const int[2]){7} };
__extension__ struct S s3 = { (volatile int[2]){7, 8} };
__extension__ struct S s4 = { (int[]){[1] = 8} };
__extension__ struct C c1 = { (int[]){7, 8} };
__extension__ struct M m1 = { (const int[][2]){{7, 8}, {1, 2}} };
__extension__ struct A a1 = { (int[]){7, 8} };
__extension__ struct S a2 = { (_Atomic int[]){7, 8} };
__extension__ int top[2] = (const int[]){5, 6};
/* A designator naming a constant the literal's type name declares. */
__extension__ static int scoped[2] = (__typeof__((int)sizeof(enum { N = 2 }))[]){ [N - 1] = 7 };
/* Nested literals of unknown bound, each its element's list: each is
   elaborated once. */
__extension__ static int nest[1][1][1] = (int[][1][1]){ (int[][1]){ (int[]){7} } };
int *f(void) {
  __extension__ static struct S st = { (const int[]){3, 4} };
  return st.a;
}
