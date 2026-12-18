/* expect: unsupported.label-address */
#pragma GCC diagnostic ignored "-Wpedantic"
int f(void) { void *p = ({ L: 0; &&L; }); goto *p; }
