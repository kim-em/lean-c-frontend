/* Issue #580: a member of struct H is of an enumerated type here and of its
   compatible integer type (unsigned int, as GCC chooses for these
   enumerators) in b.c, which are compatible (C11 6.7.2.2p4), as are the two
   struct H and the two struct S that point to them (6.2.7p1), though
   neither pair is the same type: get is declared with compatible types,
   and the read of the member is defined. GCC: exit 5. */
enum E { E0, E1, E2 };
struct H { enum E e; };
struct S { struct H *h; };
int get(struct S *s) { return s->h->e == E2; }
