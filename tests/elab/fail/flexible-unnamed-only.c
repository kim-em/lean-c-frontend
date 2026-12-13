/* expect: decl.flexible-alone -std=c17 */
/* An unnamed bit-field is not a named member. */
struct S { int :4; int a[]; };
