/* _Atomic objects defined here and updated from main.c with the
   <stdatomic.h> operations and the GCC builtins. */
#include <stdatomic.h>
_Atomic int hits = 0;
atomic_long total = 10;
_Atomic(unsigned char) small = 250;
int record(int v) { atomic_fetch_add(&total, v); return ++hits; }
