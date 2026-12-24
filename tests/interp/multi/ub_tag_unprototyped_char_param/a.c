/* Issue #580, a control: a member of struct H is a pointer to a function
   type without a prototype here and with a parameter of type char in b.c,
   which the default argument promotions change, so the two function types
   are not compatible (C11 6.7.6.3p15), nor are the two struct H or the two
   struct S that point to them (6.2.7p1). get is declared with incompatible
   types, so the call is undefined (6.5.2.2p9). */
struct H { int (*cb)(); };
struct S { struct H *h; };
int get(struct S *s) { return s == 0; }
