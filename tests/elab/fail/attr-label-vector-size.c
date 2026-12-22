/* expect: attr.label-attribute at 3:34 count 1 */
/* `vector_size` on a label is rejected by GCC 14 (#550). */
void g(void) { l: __attribute__((vector_size(16))); goto l; }
