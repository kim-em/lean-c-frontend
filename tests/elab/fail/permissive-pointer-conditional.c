/* expect: conv.incompatible-pointer -std=gnu17 -fpermissive */
int *p;
long *q;
enum { E = sizeof(1 ? p : q) };
