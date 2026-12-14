/* The external definition of add_one, which a.c's inline definition does
   not provide; add_two's is a.c's. */
int add_one(int x) { return x + 1; }
extern inline __attribute__((gnu_inline)) int add_two(int x) { return x + 2; }
int use_b(int x) { return add_two(add_one(x)); }
int (*pick(int k))(int) { return k ? add_one : add_two; }
