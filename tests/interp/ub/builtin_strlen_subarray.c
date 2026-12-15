/* expect-ub: out-of-bounds */
/* strlen stays within the row of a two-dimensional array. */
int main(void) {
  char a[2][2] = {{'a', 'b'}, {0, 0}};
  return (int)__builtin_strlen(a[0]);
}
