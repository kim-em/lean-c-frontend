/* Issue #580: the two units' struct H differ in a member's type, a pointer
   to an array of unknown length here and of length 4 in b.c, which are
   compatible (C11 6.7.6.2p6), so the two struct H are compatible, and so
   are the two struct S that point to them (6.2.7p1), though neither pair
   is the same type: get is declared with compatible types, and the call
   and the reads through b.c's objects are defined. GCC: exit 7. */
struct H { int (*p)[]; };
struct S { struct H *h; int x; };
int get(struct S *s) { return s->x + (*s->h->p)[1]; }
