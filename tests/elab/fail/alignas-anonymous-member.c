/* expect: decl.alignas-too-small -std=c17 */
struct S { _Alignas(1) struct { int y; }; };
