/* expect: attr.mode-type at 4:34 count 1 */
/* `mode` on a label, which has no type to apply it to, as GCC 14 reports
   it (#550). */
void g(void) { l: __attribute__((mode(QI))); goto l; }
