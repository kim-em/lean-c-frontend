/* More of what typing keeps as written that lowering drops (#508): the
   parameter bounds of a prototype that is not a definition's, the type
   name of `_Alignas (type)`, the arguments typing folds into a builtin's
   call (constant memory orders and weak flags, the weak flag the generic
   compare-exchange drops, both operands of the
   lock-free queries, the type selector of `__builtin_object_size`, the
   alignment of `__builtin_alloca_with_align`), a statement expression's
   value that GCC folds to an lvalue, `__builtin_complex` of constants,
   unary `+`, GNU `__extension__`, and the arguments of the attributes
   `alloc_size`, `alloc_align`, `mode` and `malloc`. */
typedef __SIZE_TYPE__ size_t;
void g(int n, int a[n++]), h(int k, int b[k * 2]);
typedef void T(int q, int c[q + 3]);
struct P { void (*fp)(int r, int d[r + 4]); };
void *m(size_t) __attribute__((alloc_size(1)));
void *al(size_t, size_t) __attribute__((alloc_align(2)));
typedef int Q __attribute__((mode(QI)));
void fr(void *);
void *k(void) __attribute__((malloc(fr, 1)));
void *k2(void) __attribute__((malloc((&fr))));
void hh(int n, void (*f)(int m, int b[n + m]));
_Alignas(long) char c;
int x;
struct T3 { char c[3]; } t3, e3, d3;
_Complex double z(void) { return __builtin_complex(1.0, 2.0); }
long f(int n, int y[n + 6], int *p) {
  _Alignas(short) char d = 0;
  void (*lp)(int t, int w[t + 7]) = 0;
  int e = 0;
  int v = __atomic_load_n(&x, 2 + 3);
  __atomic_compare_exchange_n(&x, &e, 1, 0 + 1, 5, __ATOMIC_RELAXED);
  __atomic_compare_exchange(&t3, &e3, &d3, n++, 5, 5);
  long s = sizeof(void (*)(int, int[n++]));
  s += __builtin_object_size(p, 1 + 0) + __atomic_always_lock_free(sizeof(int), 0)
    + __atomic_is_lock_free(4, 0) + *(char *)__builtin_alloca_with_align(n, 8 * 8);
  s += ({ (0, v); }) + ({ 1 ? v : v; }) + +n + __extension__ (n + 1) + ({ (0, ({ (0, v); })); });
  return s + d + (lp != 0) + y[0];
}
