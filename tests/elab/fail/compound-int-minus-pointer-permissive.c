/* expect: expr.type -fpermissive */
/* An integer -= a pointer is an error even with -fpermissive, as in GCC:
   integer minus pointer is no pointer operation. */
long f(int *p) { long x = 1; x -= p; return x; }
