/* expect: stmt.jump-into-stmt-expr */
int f(int v) { switch (v) { case 0: return ({ int r = 1; case 1: r; }); } return 0; }
