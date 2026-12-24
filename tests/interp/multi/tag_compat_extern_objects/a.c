/* Issue #580: struct H differs between the units in three compatible ways
   (an array of unknown and of constant length, an enumerated type and its
   compatible integer type, a function type without and with a prototype),
   so the two struct H are compatible, as are the two struct S that contain
   one, and both pairs are linked as compatible (C11 6.2.7p1) though they
   are not the same types. s and gp are defined in b.c and declared here
   with this unit's types; the reads through them, of the members and of
   the pointers to struct S stored in b.c's objects, are defined (6.5p7).
   GCC: exit 9. */
enum E { E0, E1, E2 };
struct H { int (*p)[]; enum E e; int (*cb)(); };
struct S { struct H h; struct S *next; };
extern struct S s;
extern struct S *gp;
int get(struct S *q);
int main(void) { return s.h.e + (*gp->h.p)[2] + get(&s) + s.h.cb(1) + (gp->next == &s); }
