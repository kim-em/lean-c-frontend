/* expect: unsupported.alignof-expr at 5:19 */
/* A member reached through a cast to a pointer to its own type: 32 if GCC
   folds it, 8 if not (#356). */
struct S { char c; long m __attribute__((aligned(32))); } s;
unsigned long n = __alignof__(((long *)&s.m)[0]);
