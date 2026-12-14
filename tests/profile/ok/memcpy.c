/* __builtin_memcpy with integer constant expressions as sizes. */
struct S { int a[4]; };
void f(struct S *d, const struct S *s) {
  __builtin_memcpy(d, s, sizeof *d);
  __builtin_memcpy(d, s, 2 * sizeof(int) + 1);
}
