/* expect: decl.redeclared at 5:8 */
/* An enumeration declared in an attribute's argument is in scope after
   it (#379 review). */
void *f(int, int, int, int) __attribute__((alloc_size(sizeof(enum { N = 1 }), N)));
enum { N = 2 };
