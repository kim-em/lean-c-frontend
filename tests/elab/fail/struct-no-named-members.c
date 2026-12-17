/* expect: decl.no-named-members -std=c11 count 2 */
/* Only unnamed bit-fields: no named member (C11 6.7.2.1p8, undefined; GCC's
   -pedantic diagnoses it as it does an empty member list). An anonymous
   structure member counts as a named one, as in GCC, so `struct t` itself
   is not diagnosed, only the anonymous structure inside it. */
struct s { int : 3; };
struct t { struct { int : 2; int : 0; }; };
union u { int a; };
struct v { int : 3; int b; };
struct w { struct { int c; }; int : 1; };
