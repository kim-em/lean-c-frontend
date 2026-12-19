/* gcc-since: 14, emitc-needs-gcc: 14 */
/* __builtin_constant_p of the truths and comparisons of addresses, as GCC 14
   folds them where it reads the builtin (#382): two declarations sharing an
   asm label are distinct objects, but their comparison is not counted as
   constant, nor any of two objects with static storage, though a static
   initialiser folds it (tests/staticdata/pointer-truth.c). */
#define K(e, v) _Static_assert(__builtin_constant_p(e) == (v), #e)
int a __asm__("shared");
extern int b __asm__("shared");
int x, y, arr[4];
struct S { int m, n; } s;
static int sx;
extern int ex;
extern int later;
extern int w __attribute__((weak));
int wd __attribute__((weak));
int wi __attribute__((weak)) = 1;
void f(void);
void fd(void) {}
__thread int tl;

/* First, before any other comparison of their addresses (GCC's folding
   of an address the unit has not defined depends on what it compared
   before): not constant. */
K(&b == 0, 0);
K(&ex == 0, 0);
K(&later == 0, 0);
K(f == 0, 0);
K(&w == 0, 0);
K(&wd == 0, 0);
K(!&w, 0);
/* The first truth of such an address at file scope is known. */
K(!&ex, 1);
K(!f, 1);

/* Two objects with static storage: never constant. */
K(&a == &b, 0);
K(&a != &b, 0);
K((&a == &b) ? (double)x : 1.0, 0);
K((unsigned long)&a == (unsigned long)&b, 0);
K(&x == &y, 0);
K(&x != &y, 0);
K(&x < &y, 0);
K(&sx == &x, 0);
K(&ex == &x, 0);
K(&w == &x, 0);
K(&tl == &x, 0);
K(f == fd, 0);
K(&arr[4] == &y, 0);
K((&x == &y) ? 1 : 2, 0);
K((&x == &y) ? (double)x : 1.0, 0);
K((&sx == &x) ? (double)x : 1.0, 0);
K((&x == &y) && 1, 0);
K((&x == &y) || x, 0);
K((long)(&x == &y), 0);

/* One object: constant, with any operator, the operands' offsets known. */
K(&a == &a, 1);
K(&b == &b, 1);
K(&x == &x, 1);
K(&x != &x, 1);
K(&x < &x, 1);
K(&arr[1] == &arr[2], 1);
K(&arr[1] < &arr[2], 1);
K(arr + 1 == arr + 2, 1);
K(&s.m == &s.n, 1);
K((void *)&s == (void *)&s.m, 1);
K(&ex == &ex, 1);
K(&w == &w, 1);
K(fd == fd, 1);
K((unsigned long)&x == (unsigned long)&x, 1);
K((long)&arr[1] - (long)&arr[0], 1);
K(&arr[3] - &arr[1], 1);
K("ab" == "ab", 1);
K("ab" + 1 == "ab" + 1, 1);
K(&x != &x ? (double)x : 1.0, 1);
K(&x == &x ? (double)x : 1.0, 0);

/* An address and a null pointer: constant when the address cannot be
   null (an object or function defined so far, not weak). */
K(&x == 0, 1);
K(&x != (void *)0, 1);
K(&a == 0, 1);
K(&sx == 0, 1);
K(&tl == 0, 1);
K(&arr[1] == 0, 1);
K(&x + 1 == 0, 1);
K("a" == 0, 1);
K(fd == 0, 1);
K(&wi == 0, 1);
K((unsigned long)&x == 0, 1);
K((unsigned long)&x > 0, 1);
K((unsigned long)&x >= 0, 1);
K((unsigned long)&x < 0, 1);
K((long)&x > 0, 0);
K(((unsigned long)&arr[0] - (unsigned long)&arr[1]) > 0 ? 1 : x, 1);
K((int *)(long)&x == &x, 1);
K((int *)(int)(long)&x == &x, 0);
K((1 ? &x : &y) == &x, 1);
K((x ? &x : &y) == &x, 0);
K(&arr[&x == 0] == arr, 1);
K(!(arr + x), 0);
K(&arr[x] == 0, 1);
K(!&x, 1);
K(&x ? 1 : x, 1);
K(&x == 0 ? x : 1, 1);
K((&x == 0) ? (double)x : 1.0, 1);
K((&a == 0) ? (double)x : 1.0, 1);
K(&x == 0 && x, 1);
K(&x != 0 || x, 1);
K((int)(long)&x == 0, 0);
K(&x == (int *)4, 0);
K(&x, 0);
K((unsigned long)&x, 0);
int later;

/* Different kinds of things: unequal, without pointer arithmetic. */
K("a" == (char *)&x, 1);
K("a" == "b", 1);
K("a" == "ab", 1);
K(&"ab"[1] == (char *)&x, 1);
K("a" + 1 == (char *)&x, 0);
K("b" == "ab" + 1, 0);
K(&"ab"[1] == &"cb"[1], 1);
K("ab" + 1 == "cd" + 1, 1);
K("ab" + 1 == "cd" + 2, 0);

/* Integer-valued pointers. */
K((int *)4 == (int *)4, 1);
K((int *)0 < (int *)4, 1);
K(&((struct S *)0)->n == 0, 1);
K((int *)8 - (int *)4 == 1, 1);

int g(int p) {
  int l1 = 0, l2 = 0, la[4] = {0};
  static int bs;
  (void)l1; (void)l2; (void)la; (void)bs; (void)p;
  /* Automatic objects: unequal to anything else, and not null. */
  K(&l1 == &l2, 1);
  K(&l1 == &x, 1);
  K(&l1 == &bs, 1);
  K(&l1 == &p, 1);
  K(&la[4] == &l2, 1);
  K(&l1 + 1 == &l2, 0);
  K(&l1 < &l2, 0);
  K(&l1 == 0, 1);
  K(&la[1] - &la[0], 1);
  K(&la[p] == 0, 1);
  K(&la[p] == &l1, 0);
  K(&la[p++] == 0, 0);
  K(!(la + p), 0);
  K((la + 1) - 1 == &l2, 1);
  K(&la[2] - 1 == &l2, 0);
  K(&l1 == &l2 + (p++, 0), 0);
  K(__builtin_add_overflow_p(1, 2, (int)(la + p == la)), 1);
  K(__builtin_add_overflow_p(1, 2, (int)(la + p++ == la)), 0);
  /* A block-scope static, an object defined so far, the function itself. */
  K(&bs ? 1 : 2, 1);
  K(&bs == 0, 0);
  K(&bs == &bs, 1);
  K(&x == 0, 1);
  K(g == 0, 0);
  K(fd == 0, 1);
  {
    static int k1 = __builtin_constant_p(&a == &b);
    static int k2 = __builtin_constant_p(&l1 == &l2);
    if (__builtin_constant_p((&a == &b) ? (double)x : 1.0))
      return -1;
    if (!__builtin_constant_p(&l1 == &x))
      return -2;
    return k1 + 2 * k2;
  }
}
