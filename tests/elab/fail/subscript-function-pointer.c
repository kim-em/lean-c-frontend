/* expect: expr.subscript */
/* GNU C allows arithmetic on function pointers, but not subscripts (GCC
   rejects them). */
void g(void) {}
void (*f(void (*p)(void)))(void) { return &p[1]; }
