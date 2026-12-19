/* expect: decl.redefinition at 4:84 */
/* A tag defined in an association that is not selected is in scope after
   it, so the second definition redefines it (#344). */
int f(void) { return _Generic(0, int: sizeof(struct T { int a; }), default: sizeof(struct T { int a; })); }
