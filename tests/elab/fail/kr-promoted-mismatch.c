/* expect: decl.conflicting-types -std=c17 */
int f(a) long a; { return 0; }
int f(int);
