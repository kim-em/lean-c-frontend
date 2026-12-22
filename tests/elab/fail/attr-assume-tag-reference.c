/* expect: expr.undeclared at 3:30 count 1 */
/* And on a tag's specifier without a body (#520). */
struct __attribute__((assume(missing))) T *p;
