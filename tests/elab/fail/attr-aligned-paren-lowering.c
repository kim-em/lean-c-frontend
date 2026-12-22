/* expect: unsupported.attribute */
/* An `aligned` at the start of parentheses around a pointer declarator
   applies to the pointed-to type, as a typedef's does (#543): lowering
   its alignment is not supported. */
int (__attribute__((aligned(2))) *p);
