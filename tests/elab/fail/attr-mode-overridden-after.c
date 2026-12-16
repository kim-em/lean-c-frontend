/* expect: attr.mode-type at 4:25 */
/* `mode(QI)` on a `double` is an error even though a later `mode(SF)`
   would give the type: each mode applies to the type the ones before give. */
double x __attribute__((mode(QI))) __attribute__((mode(SF)));
