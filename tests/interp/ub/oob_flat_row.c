/* expect-ub: pointer-arithmetic */
/* &m[0][0] points into the row m[0]: flat[5] is outside it (C11 6.5.6p8,
   J.2), although inside m. */
int main(void) {
  int m[3][4] = {{0}};
  int *flat = &m[0][0];
  return flat[1] + flat[5];
}
