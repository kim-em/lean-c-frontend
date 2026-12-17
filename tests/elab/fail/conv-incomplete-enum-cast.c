/* expect: conv.incomplete gcc=-Wno-pedantic at 6:29 count 1 */
/* A cast to an enumerated type that is incomplete at that point is
   rejected, as in GCC ("conversion to incomplete type"), although the type
   is completed later (#176). */
enum F;
double f(double d) { return (enum F)d; }
enum F { A };
