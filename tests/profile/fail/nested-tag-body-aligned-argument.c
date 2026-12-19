/* expect: profile.nested-tag-body at 5:43 count 1 */
/* An aligned attribute's argument, and a body after an aligned attribute
   whose argument names something, are resolved after later specifiers. */
enum { N = 32 };
int f(void) { __attribute__((aligned(N))) enum { N = 2 } v; return __alignof__(v) * 10 + N; }
