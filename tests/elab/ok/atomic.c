/* _Atomic types: the qualifier and the specifier, their layout, and the
   plain operators on atomic objects, which are sequentially consistent
   atomic operations (C11 6.2.6.1p9, 6.5.2.4, 6.5.16). */
_Atomic int ai = 3;
const _Atomic int cai = 4;
_Atomic(long) al;
int _Atomic *pai = &ai;
int *_Atomic api;
_Atomic(int *) aptr;
volatile _Atomic(unsigned char) auc;
_Atomic _Bool ab;
_Atomic double ad;
typedef _Atomic int atomic_int_t;
atomic_int_t at[4];

/* Atomic structures: lock-free when their size is 1, 2, 4 or 8 and the
   atomic type is aligned to it. */
struct S3 { char c[3]; };
struct P { int a, b; };
struct Big { long a, b, c; };
_Atomic struct S3 s3;
_Atomic struct P ap = { 1, 2 };
_Atomic struct Big big;

/* Atomic members change the layout of their structure. */
struct M { char c; _Atomic struct S3 s; _Atomic(char) d; };
struct M m = { 1, { { 2, 3, 4 } }, 5 };

_Static_assert(sizeof(_Atomic struct S3) == 3 && _Alignof(_Atomic struct S3) == 1, "S3");
_Static_assert(sizeof(_Atomic struct P) == 8 && _Alignof(_Atomic struct P) == 8, "P");
_Static_assert(sizeof(struct M) == 5, "M");

/* An atomic parameter and return type stay atomic in the function type. */
_Atomic int f(_Atomic int x);
_Atomic int f(_Atomic int x) { return x + 1; }

int ops(void) {
  int y = ai;
  ai = y + 1;
  ai += 2;
  ai -= y;
  ai *= 3;
  ai /= 2;
  ai %= 7;
  ai &= 0xff;
  ai |= 1;
  ai ^= 2;
  ai <<= 1;
  ai >>= 1;
  ai++;
  ai--;
  ++ai;
  --ai;
  aptr = &y;
  aptr += 2;
  aptr -= 1;
  aptr++;
  ab = 1;
  ab++;
  ad = 1.5;
  ad *= 2;
  ad++;
  auc = 200;
  auc += 100;
  struct S3 v = s3;
  s3 = v;
  struct P q = ap;
  ap = q;
  struct Big b = big;
  big = b;
  _Atomic int local = 5;
  local += cai;
  int *p = (_Atomic(int *))aptr;
  return y + local + (int)ad + *p + f(1) + at[1] + (ab ? 1 : 0) + m.d;
}

/* sizeof, _Alignof, typeof and _Generic do not access the object. */
unsigned long sz = sizeof ai + _Alignof(_Atomic struct P);
typeof(ai) another;
int g = _Generic(ai, int: 1, default: 0);

/* _Atomic in the brackets of an array parameter qualifies the adjusted
   pointer (C11 6.7.6.3p7). */
int array_param(int a[_Atomic 4]) {
  _Static_assert(_Generic(&a, int *_Atomic *: 1, default: 0), "atomic pointer");
  return a[0];
}
