/* expect: expr.incomplete */
struct s;
int f(struct s *p) { return p->x; }
