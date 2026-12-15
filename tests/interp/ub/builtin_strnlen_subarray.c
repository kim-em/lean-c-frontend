/* expect-ub: out-of-bounds */
/* strnlen stays within the row of a two-dimensional array: a[0] has no
   null character, and the one in a[1] is outside its subarray. */
int main(void) {
  char a[2][2] = {{'a', 'b'}, {0, 0}};
  return (int)__builtin_strnlen(a[0], 4);
}
