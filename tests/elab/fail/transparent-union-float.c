/* expect: attr.transparent-union gcc=-Werror */
/* A floating first member, even of the union's size: GCC ignores the
   attribute ("union cannot be made transparent"). */
union u { double d; long l; } __attribute__((transparent_union));
