/* expect: init.not-constant */
/* A conditional whose condition is not known (#631) is folded only between
   arms of the same value (GCC: not constant). */
int g;
long q = g ? 3 : 4;
