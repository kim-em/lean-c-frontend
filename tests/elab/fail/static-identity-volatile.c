/* expect: init.not-constant */
/* An operand that is not kept (#638) has no side effect: the value of a
   volatile object is one, as GCC counts it (GCC: not constant). */
volatile int g;
int q = g & 0;
