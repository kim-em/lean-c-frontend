/* expect: attr.mode-type at 4:36 */
/* As on an object, a member's `mode(QI)` on a `double` is an error even
   though a later `mode(SF)` would give the type. */
struct s { double m __attribute__((mode(QI))) __attribute__((mode(SF))); };
