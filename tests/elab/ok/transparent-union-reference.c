/* On a union that is not defined here: GCC 14 ignores it, without a
   warning, even when the definition follows (#548, as every GNU attribute
   before the tag of a specifier without a body). */
union u;
union __attribute__((transparent_union)) u *p;
union u { int *a; long *b; };
