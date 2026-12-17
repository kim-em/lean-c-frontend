/* expect-ub: no-return-value */
/* The value of a call of a function that reached its closing } is used as
   the operand of a return (C11 6.9.1p12; issue #241). */
int f(int x) {
  if (x) return 1;
}

int main(void) {
  return f(0);
}
