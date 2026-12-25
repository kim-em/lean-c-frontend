/* expect: init.not-constant */
/* String literals as the arms of a conditional whose condition is not
   known (#638) are folded only when their elements are the same, after
   the null character too (GCC: not constant). */
int g;
const char *q = g ? "a\0b" : "a\0c";
