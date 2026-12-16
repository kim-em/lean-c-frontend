/* expect: attr.mode-type at 4:31 */
/* As on an object, a parameter's `mode(QI)` on a `double` is an error
   even though a later `mode(SF)` would give the type. */
int f(double x __attribute__((mode(QI))) __attribute__((mode(SF))));
