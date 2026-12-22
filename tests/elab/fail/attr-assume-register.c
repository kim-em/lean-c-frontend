/* expect: expr.register-address count 1 */
/* The address of a `register` object in `assume`'s argument, which is
   not evaluated, is an error all the same (GCC 14; #520). */
int f(void) { register int r = 1; __attribute__((assume(&r != 0))); return r; }
