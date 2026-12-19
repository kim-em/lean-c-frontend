/* expect: attr.bad-argument */
/* alloc_size takes one or two arguments (#376). */
void *m(int, int, int) __attribute__((alloc_size(1, 2, 3)));
