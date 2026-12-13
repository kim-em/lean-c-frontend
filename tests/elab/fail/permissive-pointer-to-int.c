/* expect: conv.pointer-to-int -std=gnu17 -fpermissive */
/* -fpermissive downgrades integer-to-pointer conversions, not the reverse. */
int f(int);
int *p;
enum { E = sizeof(f(p)) };
