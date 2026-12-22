/* expect: attr.label-attribute at 4:34 count 1 */
/* `warn_if_not_aligned` on a label: "alignment may not be specified"
   (#550). */
void g(void) { l: __attribute__((warn_if_not_aligned(8))); goto l; }
