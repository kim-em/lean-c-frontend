/* expect: expr.undeclared at 5:46 count 1 */
/* `format`'s first argument is an identifier GCC 14 does not type, its
   others are expressions (`__attribute__((mode (missing)));` is accepted;
   #548). */
void g(void) { __attribute__((format(printf, missing, 2))); }
