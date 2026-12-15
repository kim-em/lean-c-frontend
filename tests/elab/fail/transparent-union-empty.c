/* expect: attr.transparent-union gcc=-Werror */
/* GCC: "union cannot be made transparent", and the attribute is ignored. */
union __attribute__((transparent_union)) u { };
