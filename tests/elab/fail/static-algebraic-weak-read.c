/* expect: init.not-constant ub */
/* A product with a factor 0 (#631) whose other factor reads an undefined
   weak object, whose address may be null, which C does not define
   (6.5.3.2p4; GCC folds it to 0, as if C defined it). */
extern int w __attribute__((weak));
int q = w * 0;
