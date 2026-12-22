/* expect: expr.undeclared at 3:23 count 1 */
/* And on a declaration that declares only a tag (#520). */
__attribute__((assume(missing))) struct S;
