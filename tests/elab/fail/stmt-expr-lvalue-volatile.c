/* expect: expr.not-lvalue */
/* A volatile lvalue: its value, read once (#392, as in GCC). */
int *f(void) { static volatile int v; return (int *)&__extension__ ({ v; }); }
