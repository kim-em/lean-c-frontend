/* expect: decl.kr-declarations */
int f(a) int a; _Static_assert(1, ""); { return a; }
