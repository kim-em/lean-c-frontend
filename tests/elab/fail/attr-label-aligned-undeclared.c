/* expect: expr.undeclared at 4:42 count 1 */
/* And on a label: `aligned` takes no identifier, so its argument is typed
   (#548). */
void g(void) { l: __attribute__((aligned(missing))); goto l; }
