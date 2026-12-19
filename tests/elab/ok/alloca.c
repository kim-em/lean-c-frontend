/* The alloca builtins (#365): __builtin_alloca, __builtin_alloca_with_align
   (an alignment in bits, converted to size_t and folded as in GCC: 64.0,
   32.0 + 32.0 and (1 ? 64 : k) are accepted)
   and __builtin_alloca_with_align_and_max (whose maximum is a hint, any
   constant), and in the GNU dialects a call of alloca declared as glibc's
   <alloca.h> declares it, or without a prototype. */
typedef __SIZE_TYPE__ size_t;
void *alloca(size_t);
void use(void *, void *, void *, void *);
void f(size_t n, int k) {
  use(__builtin_alloca(n), __builtin_alloca_with_align(n, 64), __builtin_alloca_with_align(k, 64.0),
      __builtin_alloca_with_align_and_max(n, 2147483648, (size_t)-1));
  use(alloca(n), (alloca)(k), __builtin_alloca(0), __builtin_alloca_with_align_and_max(1, 8, 0));
  use(__builtin_alloca_with_align(n, 32.0 + 32.0), __builtin_alloca_with_align_and_max(n, 64, 2.0 * 4),
      __builtin_alloca_with_align(n, (1 ? 64 : k)), (&alloca)(n));
}
void g(void) {
  void *alloca();
  use(alloca(3), alloca('c'), 0, 0);
}
