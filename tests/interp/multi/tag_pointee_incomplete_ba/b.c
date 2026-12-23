/* Issue #577, tag_pointee_incomplete_ab with the units in the other order.
   GCC: exit 9. */
struct H;
struct S { int x; struct H *h; };
extern struct S s;
int geth(void);
int main(void) { return s.x + (s.h != 0) + geth(); }
