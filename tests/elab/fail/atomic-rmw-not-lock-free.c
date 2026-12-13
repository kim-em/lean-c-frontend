/* expect: unsupported.atomic-rmw */
_Atomic unsigned __int128 x;
unsigned __int128 f(void) { return x++; }
