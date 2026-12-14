/* expect: expr.generic-duplicate */
int x = _Generic(0, int: 1, signed int: 2);
