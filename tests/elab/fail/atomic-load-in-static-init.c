/* expect: init.not-constant count 1 */
/* A load with an order that is not constant goes through libatomic, which
   is not constant: outside a function it is elaborated as a load of a
   lock-free object, which is not constant either (#62). */
int order;
long a;
int x = (__atomic_load_n(&a, order), 1);
