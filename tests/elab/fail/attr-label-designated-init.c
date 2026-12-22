/* expect: attr.label-attribute at 3:34 count 1 */
/* `designated_init` on a label is rejected by GCC 14 (#550). */
void g(void) { l: __attribute__((designated_init)); goto l; }
