/* expect-ub: effective-type */
/* An object of type int * read through an lvalue of type float *: the two
   pointer types are not compatible (C11 6.5p7). */
int main(void) {
  int x = 1;
  int *p = &x;
  float **q = (float **)&p;
  float *f = *q;
  return f != 0;
}
