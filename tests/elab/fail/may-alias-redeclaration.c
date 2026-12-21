/* expect: unsupported.attribute */
/* GCC 14 makes x may_alias from here on: the composite type. */
typedef double D __attribute__((may_alias));
extern double x;
double get(void) { return x; }
extern D x;
