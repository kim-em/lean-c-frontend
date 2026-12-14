/* expect-ub: pointer-arithmetic */
/* A cast of a[0] to its own type, unsigned char *, is kept in the AST
   (an identity conv cast) but changes nothing: the pointer is still
   limited to the row a[0] (C11 6.5.6p8). Planned evaluation: the cast is
   an operand of the addition. */
int main(void) {
  unsigned char a[2][2] = {{1, 2}, {3, 4}};
  return *(((unsigned char *)a[0]) + 3);
}
