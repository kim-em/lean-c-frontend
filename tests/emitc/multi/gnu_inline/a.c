/* GNU inline semantics (gnu_inline): `extern inline` gives an inline
   definition only, and plain `inline` an external definition. */
extern inline __attribute__((gnu_inline)) int add_one(int x) { return x + 1; }
inline __attribute__((gnu_inline)) int add_two(int x) { return x + 2; }
int use_a(int x) { return add_one(x) * 10 + add_two(x); }
