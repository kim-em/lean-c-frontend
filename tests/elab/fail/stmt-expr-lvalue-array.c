/* expect: expr.not-lvalue */
/* An array decays (#392, as in GCC). */
void f(void) { int a[2]; int (*p)[2] = &__extension__ ({ a; }); (void)p; }
