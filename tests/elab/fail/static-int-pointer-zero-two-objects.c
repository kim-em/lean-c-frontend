/* expect: init.not-constant */
/* An integer computed from addresses converted to a pointer (#629) is
   folded only where its addresses cancel out: the difference of the
   addresses of two objects, in the arm selected, is not a constant (GCC:
   not computable at load time). */
int x, y;
int *p = (int *)((int *)(long)0 ? (long)&x : (long)&x - (long)&y);
