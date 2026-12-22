/* expect: expr.sizeof-incomplete */
/* Inside the initialiser of an object whose flexible array member it
   initialises (#214), the member still has its declared incomplete type. */
struct s { int n; int d[]; };
struct s v = { sizeof (v.d), { 1 } };
