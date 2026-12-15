/* Atomic complex objects and atomic types of structures and unions that
   were incomplete when `_Atomic` was applied (milestones 9 and 14). */
_Atomic float _Complex fz = 1.5f + 2.0fi;
_Atomic double _Complex dz = -3.0 + 0.25i;
struct C { char c; _Atomic float _Complex f; _Atomic double _Complex d; } cz = { 'z', 4.0f, -1.0i };
struct S;
typedef _Atomic struct S AS;
union U;
typedef _Atomic union U AU;
struct S { int a, b; };
union U { short s; char c[3]; };
AS as = { 5, 6 };
AU au = { .c = { 1, 2, 3 } };
struct M { char c; AS s; AU u; _Atomic struct S t; } m = { 'm', { 7, 8 }, { 9 }, { 10, 11 } };
AS arr[3] = { { 1, 2 }, { 3, 4 } };
