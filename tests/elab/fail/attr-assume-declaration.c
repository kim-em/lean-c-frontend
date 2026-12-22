/* expect: expr.undeclared at 5:29 count 1 */
/* GCC 14 types `assume`'s argument on a declaration too, where it
   ignores the attribute; the declaration is made all the same (`y` is
   declared after the error; #520). */
int y __attribute__((assume(undeclared_b))); int z = sizeof y;
