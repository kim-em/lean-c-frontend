/* expect: unsupported.vla-unspecified */
/* The size of a `[*]` array in a statement expression in a later
   parameter's size: valid GNU C, which GCC accepts, but only a size
   directly in prototype scope is supported (#63). */
void g(void) { void h(int (*p)[*], int q[({ sizeof *p; })]); }
