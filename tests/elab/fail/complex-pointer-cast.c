/* expect: expr.cast */
double _Complex z;
int *f(void) { return (int *)z; }
