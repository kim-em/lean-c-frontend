/* expect: parse.expected-expression */
/* A typedef name hides the builtin of its name (#477): a call of it is an
   error, as in GCC 14. */
typedef int __builtin_trap;
int f(void) { return (__builtin_trap)(); }
