/* expect: unsupported.vla-static */
/* A static pointer to a variable length array whose declaration sets no
   bounds of its own: not supported (STATUS.md). */
void f(int n) {
  typedef int A[n];
  static A *p;
  (void)p;
}
