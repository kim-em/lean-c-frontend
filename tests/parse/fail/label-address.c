/* expect: unsupported.label-address */
void f(void) { L: ; void *p = &&L; }
