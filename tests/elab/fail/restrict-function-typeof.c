/* expect: decl.restrict */
/* `restrict` on a function type through `__typeof__` (#384). */
int f(int);
restrict __typeof__(f) *p;
