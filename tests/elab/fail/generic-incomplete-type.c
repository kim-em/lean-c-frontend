/* expect: expr.generic-type */
struct s;
int x = _Generic(0, struct s: 1, default: 2);
