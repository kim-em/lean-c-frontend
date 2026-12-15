/* expect: attr.transparent-union gcc=-Werror */
/* A bit-field first member: GCC ignores the attribute ("union cannot be
   made transparent"). */
union u { int x : 3; int y; } __attribute__((transparent_union));
