/* expect: decl.atomic-function */
/* `_Atomic` on a function type through `__typeof__` (#384). */
int f(int);
_Atomic __typeof__(f) *p;
