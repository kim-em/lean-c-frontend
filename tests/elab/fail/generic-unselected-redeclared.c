/* expect: decl.redeclared at 4:120 */
/* An enumerator declared in an association that is not selected is in
   scope after it (#344). */
int f(void) { return _Generic(0, int: 1, default: sizeof(enum { Z = 1 })) + _Generic(0, int: 1, default: sizeof(enum { Z = 1 })); }
