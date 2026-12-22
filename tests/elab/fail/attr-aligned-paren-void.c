/* expect: unsupported.attribute */
/* An `aligned` at the start of parentheses around a function declarator
   applies to the result type (#543), here `void`: not supported (GCC then
   finds `void g(void) {}` a conflicting declaration). */
void (__attribute__((aligned(32))) g(void));
