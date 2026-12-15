/* expect: profile.nonscalar-cast plain=expr.cast count 1 */
/* GCC's cast to a union type from the type of a member (never supported):
   only the profile's error. */
union U { int i; double d; };
union U f(void) { return (union U)1; }
