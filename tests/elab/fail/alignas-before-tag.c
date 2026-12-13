/* expect: decl.alignas-incomplete -std=c11 */
/* Specifiers are elaborated in order: here struct S is not complete yet. */
_Alignas(struct S) struct S { long member; } g;
