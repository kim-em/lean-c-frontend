/* expect: expr.pointer-arith */
/* The pointees are compatible, but the second is incomplete. */
long f(int n, int (*p)[n], int (*q)[]) {
  return p - q;
}
