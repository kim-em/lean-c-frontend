/* expect: conv.incompatible-pointer */
_Atomic int x;
int *p = &x;
