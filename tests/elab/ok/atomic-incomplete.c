/* `_Atomic` of structures and unions while they are incomplete
   (milestone 9): completed later, such an atomic type has the base's own
   layout, as in GCC (each variant with its qualifiers formed then); never
   completed, it records size and alignment 0. */
struct S;
typedef _Atomic struct S AS;
struct N;
_Atomic struct N *never;
union U;
extern _Atomic union U gu;
struct S { int a, b; };
union U { short s; char c[3]; };
_Static_assert(sizeof(AS) == 8 && _Alignof(AS) == 4, "");
_Static_assert(_Alignof(_Atomic struct S) == 4, "");
_Static_assert(sizeof(_Atomic union U) == 4 && _Alignof(_Atomic union U) == 2, "");
struct T { int a, b; };
_Static_assert(_Alignof(_Atomic struct T) == 8, "");
struct M { char c; AS s; };
_Static_assert(sizeof(struct M) == 12, "");
/* Another qualifier set is another variant, formed now (docs/AST.md, Atomic
   types). */
_Static_assert(_Alignof(volatile _Atomic struct S) == 8, "");
struct M2 { char c; volatile _Atomic struct S v; };
_Static_assert(sizeof(struct M2) == 16, "");
AS gs;
_Atomic union U gu;
struct S get(AS *p) { return *p; }
void put(_Atomic struct S *p, struct S v) { *p = v; }
_Atomic struct N *same(_Atomic struct N *p) { return p ? p : never; }
