/* expect: decl.duplicate-member */
struct S { int a; struct { int a; }; };
