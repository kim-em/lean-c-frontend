/* expect: unsupported.attribute */
/* A typedef of an untagged union that another declarator names too: GCC
   makes the first typedef's type a copy of the union, which the second
   keeps. */
typedef union { int *p; long l; } T __attribute__((transparent_union)), T2;
