/* expect: unsupported.transparent-union */
/* The value of a bit-field of width 3 for a bit-field member of width 3:
   GCC passes it as the member, whose type (GCC's 3-bit type) no standard
   type has; not supported. */
union u { long n; unsigned m : 3; } __attribute__((transparent_union));
int f(union u);
struct s { unsigned b : 3; } s;
int g(void) { return f(s.b); }
