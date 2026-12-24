/* Issue #580: a member of struct H is a pointer to a function type without
   a prototype here and with one in b.c, whose parameter type the default
   argument promotions leave unchanged, so the two are compatible (C11
   6.7.6.3p15), as are the two struct H and the two struct S that point to
   them (6.2.7p1), though neither pair is the same type: get is declared
   with compatible types, and the call through the member is defined.
   GCC: exit 6. */
struct H { int (*cb)(); };
struct S { struct H *h; };
int get(struct S *s) { return s->h->cb(3); }
