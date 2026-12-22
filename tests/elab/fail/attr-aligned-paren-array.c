/* expect: decl.array-alignment */
/* An `aligned` at the start of parentheses around an array declarator
   applies to the element type (#543): GCC 14, "alignment of array
   elements is greater than element size". */
int (__attribute__((aligned(32))) a[2]);
