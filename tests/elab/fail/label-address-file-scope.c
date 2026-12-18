/* expect: expr.label-outside-function */
#pragma GCC diagnostic ignored "-Wpedantic"
void *p = &&L;
