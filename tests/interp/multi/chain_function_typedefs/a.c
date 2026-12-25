/* Issue #620: the units share a chain of 40 typedefs of function types,
   each taking and returning a pointer to the one before, so that the last
   is about 2^40 nodes as a tree; struct S, with a member of the last type,
   and the functions declared in both units are compared across the units,
   and b.c's types renumbered (its own enumeration and structure come
   first), once per node of the chain. Linking them followed the tree (1.5 s
   at 18 deep). GCC: exit 12. */
enum E { E0, E1 };
struct B { int v; };
typedef struct B *(*T0)(enum E);
typedef T0 (*T1)(T0);
typedef T1 (*T2)(T1);
typedef T2 (*T3)(T2);
typedef T3 (*T4)(T3);
typedef T4 (*T5)(T4);
typedef T5 (*T6)(T5);
typedef T6 (*T7)(T6);
typedef T7 (*T8)(T7);
typedef T8 (*T9)(T8);
typedef T9 (*T10)(T9);
typedef T10 (*T11)(T10);
typedef T11 (*T12)(T11);
typedef T12 (*T13)(T12);
typedef T13 (*T14)(T13);
typedef T14 (*T15)(T14);
typedef T15 (*T16)(T15);
typedef T16 (*T17)(T16);
typedef T17 (*T18)(T17);
typedef T18 (*T19)(T18);
typedef T19 (*T20)(T19);
typedef T20 (*T21)(T20);
typedef T21 (*T22)(T21);
typedef T22 (*T23)(T22);
typedef T23 (*T24)(T23);
typedef T24 (*T25)(T24);
typedef T25 (*T26)(T25);
typedef T26 (*T27)(T26);
typedef T27 (*T28)(T27);
typedef T28 (*T29)(T28);
typedef T29 (*T30)(T29);
typedef T30 (*T31)(T30);
typedef T31 (*T32)(T31);
typedef T32 (*T33)(T32);
typedef T33 (*T34)(T33);
typedef T34 (*T35)(T34);
typedef T35 (*T36)(T35);
typedef T36 (*T37)(T36);
typedef T37 (*T38)(T37);
typedef T38 (*T39)(T38);
typedef T39 (*T40)(T39);
struct S { T40 m; int k; };
extern struct S s;
int use(struct S *p);
T0 pick(T40 unused);
int main(void) { return use(&s) + pick(0)(E1)->v + 3; }
