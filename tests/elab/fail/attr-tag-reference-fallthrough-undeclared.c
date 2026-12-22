/* expect: expr.undeclared at 5:35 count 1 */
/* Before the tag of a specifier without a body, GCC 14 ignores the
   attribute, but types its arguments (with `int k;` declared, this is
   accepted, attr-ignored-arguments.c; #548). */
struct __attribute__((fallthrough(k))) T *p;
