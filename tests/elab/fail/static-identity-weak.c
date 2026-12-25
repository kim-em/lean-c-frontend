/* expect: init.not-constant ub */
/* A difference of an operand and itself (#638) that reads an undefined
   weak object, whose address may be null, which C does not define
   (6.5.3.2p4; GCC folds it to 0, as if C defined it). */
extern int w __attribute__((weak));
int q = w - w;
