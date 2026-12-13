/* GCC's __auto_type (GCC manual, "Typeof"): the type of the initialiser
   after lvalue conversion, so without qualifiers or atomicity, and with
   arrays and functions decayed to pointers. */
const int ci = 1;
_Atomic long al;
int arr[3];
int fn(int);
__auto_type a = 1 + 2u;
__auto_type b = &ci;
__auto_type c = arr;
__auto_type d = fn;

int f(void) {
  __auto_type x = ci;
  const __auto_type y = al;
  __auto_type z = (char)1;
  __auto_type s = "str";
  x++;
  _Static_assert(_Generic(x, int: 1, default: 0), "int");
  _Static_assert(_Generic(y, long: 1, default: 0), "long");
  _Static_assert(_Generic(&y, const long *: 1, default: 0), "const");
  return x + (int)y + z + s[0] + (int)a + *b + c[0] + d(0);
}

/* The qualifiers and _Atomic of the declaration apply to the inferred
   type: restrict to a pointer, _Atomic to the inferred int. */
int g(void) {
  restrict __auto_type p = &arr[0];
  _Atomic __auto_type q = 1;
  _Static_assert(_Generic(&p, int *restrict *: 1, default: 0), "restrict");
  _Static_assert(_Generic(&q, _Atomic int *: 1, default: 0), "atomic");
  return *p + q;
}
