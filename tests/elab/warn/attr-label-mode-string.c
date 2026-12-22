/* expect: attr.ignored */
/* gcc: .mode. attribute ignored */
/* GCC 14 ignores `mode` on a label with a warning when its argument is
   not an identifier (Codex review of #550). */
void g(void) { l: __attribute__((mode("QI"))); goto l; }
