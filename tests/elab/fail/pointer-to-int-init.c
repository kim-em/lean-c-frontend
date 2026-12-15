/* expect: conv.pointer-to-int at 4:13 */
/* C11 6.5.16.1p1: initialising an int from a pointer needs a cast. */
#define NULL ((void *)0)
int t[2] = {NULL, NULL};
