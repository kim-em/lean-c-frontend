/* expect: conv.incompatible-pointer -std=c17 */
/* ISO C pairs void * only with pointers to objects (C11 6.5.15p3). */
int (*f)(void); void *p;
_Static_assert(sizeof(1 ? f : p), "");
