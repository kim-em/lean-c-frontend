/* expect: unsupported.transparent-union */
/* A later member of array type. GCC accepts `char a[8]` here but ignores the
   attribute for `char a[3]` or `char a[5]` (BLKmode); arrays are rejected. */
union u { long n; char a[8]; } __attribute__((transparent_union));
