/* expect: attr.section-not-allowed at 4:58 count 1 */
/* GCC 14 rejects `section` on a label ("section attribute not allowed for
   'l'", #550), also after another attribute. */
void g(void) { l: __attribute__((unused)) __attribute__((section("s"))); goto l; }
