/* expect: expr.undeclared at 4:41 count 1 */
/* As `hot`'s (attr-null-hot-undeclared.c), with another argument before
   it (#548). */
void g(void) { __attribute__((unused(1, missing))); }
