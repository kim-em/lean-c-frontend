/* expect: unsupported.vla-pointer-update */
/* Atomic arithmetic on a pointer to a variable length array: not supported
   (STATUS.md). */
void f(int n) {
  _Atomic(int (*)[n]) p = 0;
  p++;
}
