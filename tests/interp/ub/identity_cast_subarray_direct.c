/* expect-ub: pointer-arithmetic */
/* As identity_cast_subarray.c, with the cast evaluated on its own (an
   initialiser) before the arithmetic. */
int main(void) {
  unsigned char a[2][2] = {{1, 2}, {3, 4}};
  unsigned char *q = (unsigned char *)a[0];
  return q[3];
}
