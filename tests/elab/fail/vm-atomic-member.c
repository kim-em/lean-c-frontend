/* expect: decl.vm-member -std=c17 */
/* An atomic pointer to a variable length array is variably modified
   (C11 6.7.2.1p9). */
void f(int n) {
  struct s { _Atomic(int (*)[n]) p; } x;
  (void)x;
}
