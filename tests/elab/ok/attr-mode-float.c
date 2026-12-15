/* The floating modes SF and DF (GCC manual, Common Variable Attributes),
   as libgcc-style code spells its types: `float` and `double`, from any
   real floating type, with the qualifiers kept; also as __SF__ and __DF__.
   Checked against GCC 11, 13 and 15 with _Generic. */
typedef float SFtype __attribute__((mode(SF)));
typedef float DFtype __attribute__((mode(DF)));
typedef double SFd __attribute__((mode(__SF__)));
typedef long double DFld __attribute__((__mode__(__DF__)));
#define TY(x) _Generic((x), float: 1, double: 2, long double: 3, default: 0)
_Static_assert(TY((SFtype)0) == 1 && TY((DFtype)0) == 2, "SF, DF");
_Static_assert(TY((SFd)0) == 1 && TY((DFld)0) == 2, "from double and long double");
_Static_assert(sizeof(SFtype) == 4 && sizeof(DFld) == 8, "sizes");
const double cf __attribute__((mode(SF))) = 1.5;
_Static_assert(TY(cf) == 1 && _Generic(&cf, const float *: 1, default: 0), "qualifiers");
struct s { double m __attribute__((mode(SF))); };
_Static_assert(sizeof(struct s) == 4, "member");
SFtype add(SFtype a, DFtype b) { return a + (SFtype)b; }
/* On a parameter, before its adjustment: the prototype has a `float`. */
float pf(double __attribute__((mode(SF))) x);
_Static_assert(_Generic(&pf, float (*)(float): 1, default: 0), "parameter");
