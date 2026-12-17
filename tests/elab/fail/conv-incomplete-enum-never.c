/* expect: conv.incomplete gcc=-Wno-pedantic count 2 */
/* Casts to an enumerated type that is never completed, in a function and
   in a static initializer (#176). */
enum F;
int x = (enum F)1;
void f(int d) { (void)(const enum F)d; }
