/* lean-cfront: -std=gnu23 */
/* The constructs the typed source tree kept no node or record of before
   #514, each kept as written with its span: the parentheses around an
   atomic builtin's name, the type name of `typeof_unqual` with its
   typedef name, the `*` of `[*]`, the message of `_Static_assert` and the
   string arguments of attributes, a file-scope compound literal,
   `__real__` and `__imag__` of a real operand, an `asm` immediate folded
   from a condition, a gnu_inline body a later definition replaces, the
   expected value of a file-scope `__sync` compare-and-swap, C23
   `va_start`'s second argument, and the bound of a variably modified
   compound literal GCC takes as its object's initialiser list, and the
   parentheses around one, and the typedef name of `va_arg`'s type.
   `--emit=typed-coverage` checks them (tests/json/run.sh). */
typedef const int I;
typeof_unqual(I) u;
typeof(I) t = 1;
void f(int a[*]);
void f(int a[]);
_Static_assert(sizeof(int) == 4, "int is 4 bytes");
int s __attribute__((section(".data.s")));
[[deprecated("old")]] int old;
int y;
int *pz = (int[]){ 1, 2 };
extern inline __attribute__((gnu_inline)) int h(void) { return 1; }
int h(void) { return 2; }
__extension__ __int128 big;
unsigned long sz = sizeof(__sync_val_compare_and_swap(&big, 7, 2));
int ga[2], gb[2];
int *q(void) { int *p; __asm__("" : "=r"(p) : "i"(1.0 ? ga : gb)); return p; }
typedef long L;
struct P { int a, b; } gp = ((struct P){ 1, 2 });
int v(int n, ...) {
  __builtin_va_list ap;
  __builtin_va_start(ap, 0);
  int r = __builtin_va_arg(ap, L);
  __builtin_va_end(ap);
  return r + n;
}
double re(double x) { return __real__ x + __imag__ x; }
int g(int n) {
  int r = (__atomic_load_n)(&y, 0) + (__builtin_expect)(n, 1);
  int (*a)[n] = 0;
  int (*b)[n] = (int (*)[n + 1]){ a };
  return r + (b != 0);
}
