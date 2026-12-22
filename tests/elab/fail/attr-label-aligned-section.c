/* expect: attr.label-attribute at 4:51 count 2 */
/* Each attribute GCC 14 rejects on a label is reported (#550). */
void g(void) {
  l: __attribute__((section("s"))) __attribute__((aligned(16))); goto l; }
