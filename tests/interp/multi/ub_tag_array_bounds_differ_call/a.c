/* Issue #580, a control: the two units' struct H differ in a member's
   type, a pointer to an array of length 3 here and of length 4 in b.c,
   which are not compatible (C11 6.7.6.2p6), nor are the two struct H or
   the two struct S that point to them (6.2.7p1). get is declared with
   incompatible types, so the call is undefined (6.5.2.2p9). */
struct H { int (*p)[3]; };
struct S { struct H *h; };
int get(struct S *s) { return s == 0; }
