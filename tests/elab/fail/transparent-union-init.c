/* expect: init.type */
/* Only an argument converts into a transparent union, not an initialiser. */
typedef union { int *p; long *q; } __attribute__((transparent_union)) U;
int i;
U u = &i;
