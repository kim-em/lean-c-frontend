/* expect: attr.label-attribute at 3:34 count 1 */
/* `strict_flex_array` on a label is rejected by GCC 14 (#550). */
void g(void) { l: __attribute__((strict_flex_array(1))); goto l; }
