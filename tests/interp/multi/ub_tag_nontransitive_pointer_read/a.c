/* Issue #580, a control: this unit leaves struct H incomplete, while b.c
   and c.c complete it differently, and all three define struct S { struct
   H *h; }. This unit's struct S is compatible with b.c's and with c.c's,
   which are not compatible with each other (C11 6.2.7p1). c.c reads b.c's
   object bp, of type pointer to b.c's struct S, through an lvalue of type
   pointer to c.c's struct S, which is undefined (6.5p7); this unit's read
   of it is not. */
struct H;
struct S { struct H *h; };
int viaA(struct S **pp) { return *pp != 0; }
