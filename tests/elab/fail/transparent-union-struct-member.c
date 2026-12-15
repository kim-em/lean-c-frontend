/* expect: unsupported.transparent-union */
/* A first member of structure type, of the union's size: GCC accepts it
   (its machine mode is the union's); the frontend supports integer and
   pointer first members only. */
union u { struct { int a, b; } s; long l; } __attribute__((transparent_union));
