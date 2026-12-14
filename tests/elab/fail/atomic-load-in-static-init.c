/* expect: expr.not-constant count 1 */
/* A load with an order that is not constant goes through libatomic, which
   needs a function to call it from. */
int order;
long a;
int x = (__atomic_load_n(&a, order), 1);
