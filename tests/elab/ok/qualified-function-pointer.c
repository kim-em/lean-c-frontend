/* Pointers to qualified function types (C17 6.7.3p9 leaves them undefined;
   GCC reads `const` as __attribute__((const)) and `volatile` as
   __attribute__((noreturn)), #384), under __extension__, which keeps GCC's
   -pedantic-errors from rejecting each mention: calls through them, `*p`
   and `(*p)(...)`, dropping the qualifiers in a conversion (silent), the
   conditional of two of them (the qualifiers both have), comparisons,
   casts, _Generic (the controlling pointer's function qualifiers go), a
   parameter, and a transparent union whose first member's pointee would
   add `const` to the argument's, so that GCC takes the second, silently. */
typedef int FT(int);
__extension__ typedef const FT CFT;
__extension__ typedef volatile FT VFT;
int f(int x) { return x + 1; }
__extension__ CFT *pc;
__extension__ VFT *pv;
FT *pu = f;
__extension__ int g(CFT *q, int x) { return q(x) + (*q)(x); }
__extension__ int h(int c) {
  pu = pc;
  pu = pv;
  FT *r = c ? pc : pv;
  return pc(1) + (*pc)(2) + (**pc)(3) + r(4) + (pc == pu) + (pc != (CFT *)0) +
         ((FT *)pc)(5) + _Generic(pc, FT *: 1, CFT *: 2, default: 3) + g(pc, 6) +
         (int)sizeof pc;
}
__extension__ typedef union { CFT *cp; FT *p; } __attribute__((transparent_union)) U;
__extension__ void take(U u);
__extension__ void give(FT *x) { __extension__ take(x); }
