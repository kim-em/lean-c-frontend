/* expect: init.not-constant */
/* x | -1 is folded (#638) only of all ones in the type of the result:
   0xffffffff, an unsigned int converted to long, is not all ones of long
   (GCC: not constant). */
long l;
long q = l | 0xffffffff;
