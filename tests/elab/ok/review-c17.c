/* lean-cfront: -std=c17. Flexible arrays, alignment, old-style definitions, constant expressions and __extension__. */
/* A tentative definition takes the alignment of the type it is completed with. */
struct T1 t1;
struct T1 { double d; };
/* A flexible array member after an anonymous structure, and a structure
   with one as a union member. */
struct F1 { struct { int x; }; int a[]; };
struct F2 { int x; int a[]; };
union U1 { struct F2 s; double x; };
/* _Alignas after a completed tag in the same specifiers, and on members. */
struct A1 { long member; } _Alignas(struct A1) a1;
struct A2 { char c; _Alignas(16) int i; };
/* The parameter is a pointer by the time the next one is declared. */
void pa(int a[], int b[sizeof a == sizeof(int *) ? 1 : -1]);
/* Old-style definitions are compatible with prototypes of the promoted
   parameter types. */
int k1(a, b) int a; double b; { return a + (int)b; }
int k1(int, double);
int k2(void);
int k2() { return 0; }
/* Integer constant expressions. */
_Static_assert((_Bool)0.5, "");
_Static_assert(!(_Bool)0.0, "");
_Static_assert((int)(_Bool)0.5, "");
_Static_assert(1 || 1/0, "");
_Static_assert(1 ? 1 : (0, 1), "");
_Static_assert(sizeof(__builtin_expect(1, 1)) == sizeof(long), "");
/* Brace elision in an array of unknown size. */
struct P { int x, y; } pa2[] = { 1, 2, 3 };
_Static_assert(sizeof pa2 == 2 * sizeof(struct P), "");
int pa3[][2] = { 1, 2, 3, { 4 }, 5 };
_Static_assert(sizeof pa3 == 3 * sizeof(int[2]), "");
char pa4[][3] = { "ab", "c", { 'd' } };
_Static_assert(sizeof pa4 == 9, "");
/* Bit-fields promote by width. */
struct B { unsigned a : 3; unsigned d : 32; } bb;
_Static_assert(_Generic(+bb.a, int: 1, default: 0), "");
_Static_assert(_Generic(+bb.d, unsigned: 1, default: 0), "");
_Static_assert(_Generic(bb.a + 0u, unsigned: 1, default: 0), "");
/* GNU extensions inside __extension__. */
__extension__ _Static_assert(sizeof(void) == 1, "");
__extension__ struct E1 { };
__extension__ int z0[0];
__extension__ struct F2 fa2[2];
struct T2 { int a; __extension__ struct E2 { } s; };
