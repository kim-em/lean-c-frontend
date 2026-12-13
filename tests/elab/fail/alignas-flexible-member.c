/* expect: decl.alignas-too-small -std=c17 */
struct S { int x; _Alignas(1) int a[]; };
