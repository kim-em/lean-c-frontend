/* expect: conv.incompatible at 6:46 */
/* A declaration of an object after the value of a statement expression
   leaves it without one, as in GCC (#447); a typedef name, a tag or a
   function there does not (`({ 1L; typedef int T; })` is a `long`). */
int g(void);
long f(void) { long r = 0; r = __extension__ ({ 1L; typedef int T; int y = g(); }); return r; }
