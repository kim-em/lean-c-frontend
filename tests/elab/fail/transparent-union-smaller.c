/* expect: attr.transparent-union gcc=-Werror */
/* The first member is smaller than the union: GCC ignores the attribute
   ("union cannot be made transparent"). */
union u { char c; int i; } __attribute__((transparent_union));
