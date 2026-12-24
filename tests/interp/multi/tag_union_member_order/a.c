/* Issue #580: the two units declare union U's members in different orders.
   C11 6.2.7p1 requires the same order of a structure's members, not of a
   union's (members of the same names, of compatible types), so the two
   union U are compatible, as are the two struct S that contain one and the
   two struct T that point to them, though no pair is the same type. The
   object s of b.c is one object of compatible types, and the calls and
   reads are defined. GCC: exit 42. */
union U { int i; long l; char c[8]; };
struct S { int k; union U u; };
struct T { struct S *s; };
extern struct S s;
long viaB(union U *p);
int viaT(struct T *t);
int main(void) { s.u.l = 40; struct T t = {&s}; return (int)(viaB(&s.u) + s.k) + viaT(&t); }
