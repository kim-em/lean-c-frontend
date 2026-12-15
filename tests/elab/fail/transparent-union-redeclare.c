/* expect: unsupported.transparent-union */
/* GCC treats a parameter of a transparent union type as compatible with
   one of a member's type, so that this definition matches the earlier
   declaration (and the composite type has the member's type). The frontend
   compares the parameter types as C does, and does not support this. */
typedef union { int *p; void *v; } __attribute__((transparent_union)) U;
int f(U);
int f(int *p) { return !!p; }
