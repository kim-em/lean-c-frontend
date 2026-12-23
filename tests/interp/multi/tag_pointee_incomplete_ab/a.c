/* Issue #577, a control: this unit's struct H is incomplete and b.c
   completes it, so the two struct S, which point to it, are compatible
   (C11 6.2.7p1) and s is one object of one type. GCC: exit 9.
   (tag_pointee_incomplete_ba: the same units in the other order.) */
struct H;
struct S { int x; struct H *h; };
extern struct S s;
int geth(void);
int main(void) { return s.x + (s.h != 0) + geth(); }
