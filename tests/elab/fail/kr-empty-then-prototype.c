/* expect: decl.conflicting-types -std=c17 */
/* A definition with an empty parameter list has zero parameters. */
int f() { return 0; }
int f(int);
