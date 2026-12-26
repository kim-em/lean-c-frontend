/* expect: unsupported.init-range at 6:47 */
/* A GNU range designator with a value that is not constant, in a compound
   literal of a parameter's size expression outside a function (#510): GCC
   14 evaluates the value once, into an object the function would hold. */
int one(void);
int f(int n, int (*a)[(int[2]){[0 ... 1] = one()}[0] + n]) { return sizeof *a; }
