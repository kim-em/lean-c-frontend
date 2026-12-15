/* expect-ub: out-of-bounds */
/* `++` on an `_Atomic` pointer is pointer arithmetic (C11 6.5.16.2p3), not
   the address arithmetic of the fetch builtins: the pointer keeps the
   bounds of its subarray, so `p[1]`, past the end of `a[0]`, is undefined. */
int a[2][2];
int main(void) {
  _Atomic(int *) p = a[0];
  p++;
  return p[1];
}
