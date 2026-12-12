/* dialects: gnu11 gnu17 gnu23 */
/* GNU extensions: zero-length arrays, empty structures, a structure with a
   flexible array member inside another, sizeof(void) arithmetic types. */
struct g1 { int n; char z[0]; };
struct g2 { };
struct g3 { char c; struct g2 e; int i; };
struct g4 { int n; char d[]; };
struct g5 { char c; struct g4 f; };
union g6 { };
struct g7 { char a[0]; char b; long c[0]; };
