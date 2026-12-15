/* expect: unsupported.atomic-rmw -fpermissive */
/* An atomic integer += a pointer, which GCC accepts with -fpermissive,
   would need an atomic read-modify-write of the pointer sum. */
_Atomic long x;
void f(int *p) { x += p; }
