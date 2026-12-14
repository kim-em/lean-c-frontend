/* expect: conv.pointer-to-int -std=gnu17 */
/* An integer from a pointer without a cast is an error (without
   -fpermissive, a warning: warn/pointer-to-int-permissive.c). */
int f(int);
int *p;
enum { E = sizeof(f(p)) };
