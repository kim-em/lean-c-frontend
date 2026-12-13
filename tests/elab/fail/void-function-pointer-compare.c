/* expect: conv.incompatible-pointer -std=c17 */
/* ISO C compares void * only with pointers to objects (C11 6.5.9p2). */
int (*f)(void); void *p;
_Static_assert(sizeof(f == p), "");
