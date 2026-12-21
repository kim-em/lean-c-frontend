/* expect: unsupported.alignof-expr at 7:31 */
/* A comma expression whose left operand is a call of a function whose
   first attribute conflicting with `noreturn` is not `pure` or `const`
   (GCC 14: 1 here; 8 for a `const` function, `alignof_comma.c`), which a
   later declaration might still make `pure` or `const` (#447 review). */
int f(void) __attribute__((returns_twice));
long *p; int g(void) { return __alignof__(*(char *)(f(), p)); }
