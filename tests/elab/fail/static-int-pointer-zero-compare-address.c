/* expect: init.not-constant */
/* An integer-valued pointer from addresses that cancel out (#629) compared
   with an address, which it may equal, as `(int *)4 == &x` (GCC: not
   constant). */
int x;
int q = (int *)((long)&x * 0 + 4) == &x;
