/* expect: expr.register-address */
/* Nor can that of a register variable (#392, as in GCC). */
int *g(void) { register int r = 1; return &__extension__ ({ __extension__ ({ r; }); }); }
