/* expect: init.flexible-nonstatic */
/* A flexible array member of an automatic object cannot be initialised, as
   in GCC (#214). */
struct s { int n; char d[]; };
void f(void) { struct s v = { 1, "ab" }; (void)v; }
