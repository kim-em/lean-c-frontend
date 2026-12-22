/* expect: attr.section-not-allowed at 5:34 count 2 */
/* Unlike `aligned` (attr-label-aligned-undeclared.c), a `section` whose
   argument is in error is rejected on a label all the same, as by GCC 14
   (#550). */
void g(void) { l: __attribute__((section(missing))); goto l; }
