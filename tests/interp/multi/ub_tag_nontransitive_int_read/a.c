/* Issue #580 (Codex review), a control: this unit leaves struct H
   incomplete, while b.c and c.c complete it differently, and all three
   define struct S { struct H *h; }. This unit's struct S is compatible
   with b.c's and with c.c's (C11 6.2.7p1), which are not compatible with
   each other; its pointer type is compatible with neither int * nor
   anything but those. c.c reads ap, of type pointer to this unit's struct
   S, through an lvalue of type int *, which is undefined (6.5p7). */
struct H;
struct S { struct H *h; };
struct S *ap;
void *apv = &ap;
