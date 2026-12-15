/* expect: profile.nonscalar-cast at 5:27 */
/* A cast of a structure to its own type, which GCC accepts (C11 6.5.4p2
   requires a scalar type or void). */
struct S { int a; } s;
struct S f(void) { return (struct S)s; }
