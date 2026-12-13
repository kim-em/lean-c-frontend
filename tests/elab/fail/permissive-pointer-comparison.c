/* expect: conv.incompatible-pointer -std=gnu17 -fpermissive */
/* -fpermissive downgrades incompatible pointer assignment only. */
int *p;
long *q;
enum { E = sizeof(p == q) };
