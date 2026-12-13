/* expect: decl.redeclared at 2:21 count 1 */
int f(a) int a; int a; { return 0; }
