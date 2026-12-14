int is_even(unsigned);
unsigned long collatz_next(unsigned long);
int is_odd(unsigned n) { return n == 0 ? 0 : is_even(n - 1); }
static unsigned long (*const next)(unsigned long) = collatz_next;
int collatz_steps(unsigned long n) { return n == 1 ? 0 : 1 + collatz_steps(next(n)); }
