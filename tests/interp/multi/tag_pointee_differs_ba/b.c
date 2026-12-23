/* Issue #577, tag_pointee_differs_ab with the units in the other order:
   a.c's struct S and this unit's are not compatible, their struct H
   differing. GCC: exit 2. */
struct H { long b; };
struct S { int x; struct H *h; };
int get(void);
int main(void) { struct S s; (void)s; return get(); }
