/* expect-ub: pointer-arithmetic */
/* `+=` on an `_Atomic` pointer is pointer arithmetic (C11 6.5.16.2p3):
   out of its array it is undefined, even if a later `-=` comes back. */
int a[4];
int main(void) {
  _Atomic(int *) p = a;
  p += 1000;
  p -= 998;
  return *p;
}
