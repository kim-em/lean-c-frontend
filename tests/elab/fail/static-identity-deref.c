/* expect: init.not-constant ub */
/* A comparison of an operand with itself (#638) that reads through a
   pointer whose value is not known, which C does not define where it does
   not point to an object (6.5.3.2p4; GCC folds it to 1, as if C defined
   it). */
int g;
int *p = &g;
int q = *p == *p;
