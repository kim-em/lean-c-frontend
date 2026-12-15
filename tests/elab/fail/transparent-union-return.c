/* expect: conv.incompatible */
/* Only an argument converts into a transparent union, not a return value. */
typedef union { int *p; long *q; } __attribute__((transparent_union)) U;
U f(int *p) { return p; }
