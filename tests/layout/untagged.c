/* Untagged composites, reached through typedefs, objects, pointers and
   arrays, and nested in other composites. */
typedef struct { int t; char u; } T1;
struct { short z; double d; } obj1, *pobj1;
typedef struct { char c; long l; } *PT2;
typedef union { int i; char c[5]; } UA3[3];
struct { struct { char a; int b; } in; union { short s; long l; }; } obj4;
typedef const struct { unsigned f : 5; unsigned g : 9; } CT5;
