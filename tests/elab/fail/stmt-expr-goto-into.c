/* expect: stmt.jump-into-stmt-expr */
int f(void) { goto L; return ({ L:; 2; }); }
