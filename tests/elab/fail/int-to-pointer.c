/* expect: conv.int-to-pointer */
int x;
int a[sizeof((int *)0 == 1)];
