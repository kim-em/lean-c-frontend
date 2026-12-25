/* expect: init.not-constant */
/* A product with a factor 0 is 0 whatever the other factor (#631), but not
   when that factor reads a volatile object, an access (GCC: not constant). */
volatile int v;
int q = v * 0;
