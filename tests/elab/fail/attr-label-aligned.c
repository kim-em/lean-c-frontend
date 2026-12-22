/* expect: attr.label-attribute at 4:34 count 1 */
/* GCC 14 rejects `aligned` on a label, which it checks as a declaration
   ("alignment may not be specified for 'l'", #550). */
void g(void) { l: __attribute__((aligned(8))); goto l; }
