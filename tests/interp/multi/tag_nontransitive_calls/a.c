/* Issue #580: this unit leaves struct H incomplete, while b.c and c.c
   complete it differently, and all three define struct S { struct H *h; }.
   By C11 6.2.7p1 this unit's struct S is compatible with b.c's and with
   c.c's, which are not compatible with each other (compatibility across
   units is not transitive), so use and ptr are declared with compatible
   types in each unit and neither call is undefined. use also reads each
   caller's h, and ptr reads the struct S * object of b.c. GCC: exit 9.
   (The six orders of the units: tests/cli/run.sh.) */
struct H;
struct S { struct H *h; };
int use(struct S *s) { return s->h != 0; }
int ptr(struct S **pp) { return (*pp)->h != 0; }
