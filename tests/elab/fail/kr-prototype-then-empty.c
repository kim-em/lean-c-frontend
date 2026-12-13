/* expect: decl.conflicting-types -std=c17 */
int f(int);
int f() { return 0; }
