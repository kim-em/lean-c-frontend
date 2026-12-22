/* expect: expr.undeclared at 3:28 count 1 */
/* And on an enumeration's specifier without a body (#520). */
enum __attribute__((assume(missing, 2))) E *q;
