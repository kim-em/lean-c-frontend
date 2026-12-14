/* expect: profile.stmt-expr at 2:27 */
int f(int x) { return 1 + ({ int y = x; y * 2; }); }
