/* gcc-since: 15, emitc-needs-gcc: 15 */
/* Pointer arithmetic on pointers to variable length arrays of unspecified
   size `[*]` in a later parameter of a prototype: valid C (C11
   6.7.6.2p4-5: such arrays are complete types, and the size, not an
   integer constant expression, is treated as `[*]` and never evaluated).
   GCC 15 accepts it; GCC 11 to 14 reject it ("arithmetic on pointer to an
   empty aggregate"). #63. */
void f(int (*p)[*], int q[p - p]);
void g(int (*p)[*], int (*r)[*], int q[(p + 1) - r]);
