/* expect: init.not-constant */
/* The address of a weak symbol the unit does not define may be null, so a
   condition on it is not constant (GCC: "initializer element is not
   constant"). */
extern int w __attribute__((weak));
int a, b;
int *p = &w ? &a : &b;
