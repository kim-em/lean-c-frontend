/* expect: attr.bad-argument */
/* transparent_union takes no arguments. */
union u { int *p; } __attribute__((transparent_union(1)));
