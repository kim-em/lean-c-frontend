/* expect: attr.mode-type at 4:51 */
/* The `mode(QI)` after the declarator applies first, to the `double`,
   though the specifiers' `mode(SF)` would give the type. */
double __attribute__((mode(SF))) x __attribute__((mode(QI)));
