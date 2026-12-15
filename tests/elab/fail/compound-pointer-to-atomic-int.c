/* expect: unsupported.atomic-rmw -fpermissive */
/* An atomic integer += a pointer is an atomic read-modify-write, supported
   on a lock-free object only (warn/compound-pointer-to-atomic-int-permissive.c). */
_Atomic __int128 x;
void f(int *p) { x += p; }
