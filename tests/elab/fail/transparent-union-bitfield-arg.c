/* expect: conv.incompatible */
/* The value of a bit-field of width 3 has GCC's 3-bit type, which no
   member's type is compatible with (the member has the bit-field's declared
   type): GCC rejects the call ("incompatible type for argument 1"). */
union u { long n; unsigned m; } __attribute__((transparent_union));
int f(union u);
struct s { unsigned b : 3; } s;
int g(void) { return f(s.b); }
