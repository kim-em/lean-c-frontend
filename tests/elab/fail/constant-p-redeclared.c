/* expect: decl.redeclared at 4:83 */
/* An enumerator declared in the operand of __builtin_constant_p is in
   scope after it (#344). */
int f(void) { return __builtin_constant_p(sizeof(enum { K = 1 })) + sizeof(enum { K = 2 }); }
