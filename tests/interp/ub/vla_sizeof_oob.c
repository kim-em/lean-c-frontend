/* expect-ub: pointer-arithmetic */
/* The operand of sizeof of variable length array type is evaluated
   (C11 6.5.3.4p2): a[3] is out of bounds. */
int main(void) {
  int n = 2;
  int a[n][n];
  return (int)sizeof a[3];
}
