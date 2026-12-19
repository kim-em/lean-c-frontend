/* expect: profile.nested-tag-body at 10:13 count 13 also=stmt-expr */
/* Every other nested position: a cast, a compound literal in an array of
   inferred length's initialiser, _Alignof, typeof
   of a type, an attribute argument, _Alignas, __builtin_va_arg,
   __builtin_offsetof, __builtin_types_compatible_p, the argument of a
   builtin that does not evaluate it (here in a statement expression),
   an array bound in a declaration and a body inside one; _Alignas and
   attributes with literal arguments alone (aligned(16)) are accepted. */
int f(void *p, __builtin_va_list ap) {
  int a = ((struct P { int x; } *)p)->x;
  int bs[] = { (struct { int x; }){1}.x }, b = bs[0];
  int c = _Alignof(struct { char c; long l; });
  __typeof__(struct Q { int x; }) d = {1};
  int e __attribute__((aligned(sizeof(struct { long x; })))) = 0;
  _Alignas(sizeof(long)) struct { int x; } g = {1};
  int h = __builtin_va_arg(ap, struct { int x; }).x;
  int i = __builtin_offsetof(struct { int x; int y; }, y);
  int j = __builtin_types_compatible_p(struct { int x; }, int);
  int k = __builtin_constant_p(({ union { int x; } u = {1}; u.x; }));
  char l[sizeof(struct { char c[3]; })];
  int m = sizeof(struct { enum { M = 1 } e; });
  return a + b + c + d.x + e + g.x + h + i + j + k + (int)sizeof l + m + M;
}
