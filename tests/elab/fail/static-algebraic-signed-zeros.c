/* expect: init.not-constant */
/* Arms of the same value (#631) are the same bits: 0.0 and -0.0 are not
   (GCC: not constant). */
int g;
double q = g ? 0.0 : -0.0;
