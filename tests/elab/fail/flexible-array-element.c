/* expect: decl.flexible-array-element -std=c17 */
struct S { int x; int a[]; };
struct S a[2];
