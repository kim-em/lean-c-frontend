/* expect: expr.generic-default */
int x = _Generic(0, default: 1, default: 2);
