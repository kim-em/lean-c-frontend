/* expect: attr.transparent-union gcc=-Werror */
/* An aligned union larger than its first member: GCC ignores the attribute
   ("union cannot be made transparent"). */
union u { int a; } __attribute__((transparent_union, aligned(8)));
