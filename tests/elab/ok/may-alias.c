/* GCC's may_alias (#480; docs/AST.md, May-alias types): on typedefs, in
   every position GCC takes it, on objects, members, parameters, pointer
   declarators and structure and union definitions, with the
   compatibility and composite types GCC gives the types. */
#if !__has_attribute(may_alias) || !__has_attribute(__may_alias__)
#error "__has_attribute(may_alias) is 0"
#endif
typedef double D __attribute__((may_alias));
typedef int __attribute__((__may_alias__)) I;
typedef __attribute__((may_alias)) long L;
typedef double *DP __attribute__((may_alias));
typedef double __attribute__((may_alias)) *DP2, DQ;
typedef double DR, __attribute__((may_alias)) DS;
typedef D *PD;
typedef const D CD;
typedef _Atomic D AD;
typedef _Atomic(D) AD2;
typedef void V __attribute__((may_alias));
typedef D D2 __attribute__((may_alias));
/* A redefinition that differs in may_alias keeps the first type. */
typedef double D3;
typedef double D3 __attribute__((may_alias));
struct __attribute__((may_alias)) S { int a; double d; };
struct S2 { int a; } __attribute__((may_alias));
union U { int i; float f; } __attribute__((__may_alias__));
struct M { D m; double n __attribute__((may_alias)); };
D gd;
double x2 __attribute__((may_alias));
double *__attribute__((may_alias)) gp;
double (__attribute__((may_alias)) *gq);
extern D ge;
extern double ge;
extern D *gr;
extern double *gr;
__typeof__(gd) tg;
_Static_assert(__builtin_types_compatible_p(D, double), "D is compatible with double");
_Static_assert(__builtin_types_compatible_p(D *, double *), "so are pointers to them");
_Static_assert(__builtin_types_compatible_p(AD, _Atomic double), "and atomic versions");
_Static_assert(_Generic((D)0, double: 1, default: 0), "_Generic does not tell them apart");
_Static_assert(_Generic((double *)0, PD: 1, default: 0), "nor pointers to them");
_Static_assert(sizeof(D) == sizeof(double) && _Alignof(D) == _Alignof(double), "same layout");
D *pd;
double *pp;
int c;
void f(D x, PD p, DP q, struct S *s) {
  __auto_type a = x;
  D l = x + 1;
  *(D *)&l = 2;
  pd = pp;
  pp = pd;
  pp = c ? pd : pp;
  __typeof__(*(c ? pd : pp)) t = 0;
  (void)a; (void)p; (void)q; (void)t; (void)s->a;
}
