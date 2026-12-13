/* expect: decl.conflicting-types -std=c17 */
/* The prototype parameter must be compatible with the promoted type. */
int f(char);
int f(a) char a; { return 0; }
