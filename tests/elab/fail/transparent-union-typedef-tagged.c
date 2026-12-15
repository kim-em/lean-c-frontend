/* expect: unsupported.attribute */
/* A typedef of a tagged union: GCC makes the typedef's type a transparent
   copy of the union, incompatible with it. */
union u { int *p; long l; };
typedef union u T __attribute__((transparent_union));
