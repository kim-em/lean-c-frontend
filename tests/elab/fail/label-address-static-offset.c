/* expect: unsupported.label-address */
#pragma GCC diagnostic ignored "-Wpedantic"
int f(void) { static void *p = (char *)&&L + 1; L: return p != 0; }
