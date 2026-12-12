/* lean-cfront: -std=c17 */
/* GNU-only syntax is accepted under __extension__ in an ISO dialect. */
__extension__ int a[3] = { [0 ... 1] = 1 };
__extension__ int f(int x) {
  switch (x) { case 1 ... 2: break; }
  return ({ int y = x; y; });
}
int g(int x) { return __extension__ ({ x + 1; }); }
struct S { __extension__ struct { int q; }; int r; };
void h(void) {
  __extension__ int z[2] = { [0 ... 1] = 2 };
  (void)z;
}
