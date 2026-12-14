/* struct Outer is spelled the same in both units, but contains a different
   struct Inner by value in each: the two are distinct types (C11 6.2.7p1
   compares the members' types), and each unit keeps its own. */
struct Inner { int a; };
struct Outer { struct Inner i; };
int fa(void) { struct Outer o = { { 5 } }; return o.i.a * 100 + (int)sizeof o; }
