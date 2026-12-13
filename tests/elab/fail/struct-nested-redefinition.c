/* expect: decl.nested-redefinition at 3:12 */
/* The inner definition is of the tag being defined, not a completion. */
struct S { struct S { int x; } a; int b; };
