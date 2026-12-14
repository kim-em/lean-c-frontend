/* Mutually recursive functions in different units, one of them through a
   pointer that the other unit's static data holds. */
int is_odd(unsigned);
int is_even(unsigned n) { return n == 0 ? 1 : is_odd(n - 1); }
int collatz_steps(unsigned long n);
unsigned long collatz_next(unsigned long n) { return n % 2 ? 3 * n + 1 : n / 2; }
