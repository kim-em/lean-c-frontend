/* expect: unsupported.flexible-init */
/* A flexible array member initialised in a nested context, the member of a
   member (#214): GCC accepts it, but its symbol's size does not count the
   elements, so it is unsupported; only a declared object's own member is
   initialised (tests/elab/ok/flexible-init.c). */
struct s { int n; int a[]; };
struct t { int x; struct s s; } v = { 1, { 2, { 3 } } };
