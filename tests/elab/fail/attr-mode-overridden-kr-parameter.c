/* expect: attr.mode-type at 4:34 */
/* As on a prototype's parameter, a K&R parameter's `mode(DI)` on a
   `double` is an error even though a later `mode(SF)` would give the type. */
int f(x) double x __attribute__((mode(DI))) __attribute__((mode(SF))); { return 0; }
