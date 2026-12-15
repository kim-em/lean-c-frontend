/* What --reject=nonscalar-cast and --reject=bit-field-type accept: casts
   to void and to scalar types, a structure assigned and returned without a
   cast, and the ordinary uses of bit-fields, including in arithmetic in
   their own types. sizeof, _Alignof, typeof, __auto_type and _Generic see
   only types that are not GCC's types of bit-field widths. */
struct S { int f : 5; unsigned g : 3; unsigned long x : 40; int w : 32; unsigned long full : 64; } s;
struct T { int a; } t;
struct T copy(void) { struct T u = t; return u; }
long use(void) {
  (void)t;
  (void)s.f;
  s.f = -3;
  s.g++;
  s.x = s.x + 1;
  long a = s.f + s.g + (long)s.x;
  unsigned long b = (unsigned long)(s.x * 2) + s.full;
  a += sizeof (s.f + 0) + sizeof (s.g + 1u) + _Alignof (int);
  a += sizeof ((0, s.w)) + sizeof ((0, s.full)) + sizeof (s.x + 0UL);
  a += _Generic(s.w, int: 1, default: 0) + _Generic(s.f + 0, int: 1, default: 0);
  __typeof__ (s.f + 1) c = 1;
  __auto_type d = (long)s.x;
  __auto_type e = (0, s.full);
  int arr[sizeof (s.full + 0) == 8 ? 1 : -1];
  (void)arr;
  return a + (long)b + c + d + (long)e + (s.x == 0) + (s.f < 0 ? 1 : 2);
}
