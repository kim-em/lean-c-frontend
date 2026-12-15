/* expect: profile.nonscalar-cast count 1 */
/* A cast of a union to its own type, through a qualified typedef. */
typedef union U { int i; double d; } U;
U u;
int f(void) { return ((const U)u).i; }
