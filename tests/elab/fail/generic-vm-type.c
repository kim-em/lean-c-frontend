/* expect: expr.generic-type */
int f(int n) { return _Generic(0, int (*)[n]: 1, default: 2); }
