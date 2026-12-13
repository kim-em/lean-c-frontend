/* expect-ub: pointer-arithmetic */
/* Pointer arithmetic past an array member that is not the structure's
   last. */
struct S { int a[2]; int b; };
int main(void) {
  struct S s = {{1, 2}, 3};
  int *p = s.a + 3;
  return p != 0;
}
