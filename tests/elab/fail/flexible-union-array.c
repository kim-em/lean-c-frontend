/* expect: decl.flexible-array-element -std=c17 */
struct S { int x; int a[]; };
union U { union { struct S s; } v; double x; };
union U a[2];
