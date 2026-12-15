/* expect: unsupported.transparent-union */
/* Pointers to function types that differ in a parameter of a transparent
   union type and one of a member's type: compatible for GCC, not
   supported (as for transparent-union-redeclare.c). */
typedef union { int *p; void *v; } __attribute__((transparent_union)) U;
int g(int *p);
int (*fp)(U) = g;
