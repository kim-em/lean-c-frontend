/* expect: attr.ignored */
/* gcc: requested alignment .0. is not a positive power of 2 */
/* GCC 14 ignores `aligned (0)` on a label with a warning, where it rejects
   another alignment there (Codex review of #550). */
void g(void) { l: __attribute__((aligned(0))); goto l; }
