/* expect: init.not-constant */
/* An operand that is not kept (#638) has no side effect: the value of an
   atomic object is one, as GCC counts it (GCC: not constant). */
_Atomic int ag;
int q = ag - ag;
