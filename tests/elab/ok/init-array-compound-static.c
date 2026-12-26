/* A compound literal of an array's type initialises the array, in a
   static initialiser, as the list it holds (a GNU extension), as in GCC 14
   (#349): alone, in parentheses, as an element without and with a
   designator, in a GNU range, as a member, at file scope and in a
   block-scope static object. In an automatic initialiser it is an error
   (tests/elab/fail/init-array-range-compound.c). */
__extension__ int a[3] = ((const int[]){1, 2, 3});
__extension__ int b[2][3] = { (int[3]){1, 2, 3}, [1] = (int[]){4, 5, 6} };
__extension__ int c[3][3] = { [0 ... 1] = (int[3]){7, 8, 9}, [2] = { 0 } };
__extension__ struct S { int x; int m[3]; } s = { 1, (int[3]){2, 3, 4} };
__extension__ struct S t = { .m = (const int[3]){5, 6, 7} };
int *f(void) {
  __extension__ static int d[2][3] = { [0 ... 1] = (int[3]){1, 1, 1} };
  return d[1];
}
