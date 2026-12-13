/* expect: decl.flexible-not-last -std=c17 */
struct S { int x; int a[], b; };
