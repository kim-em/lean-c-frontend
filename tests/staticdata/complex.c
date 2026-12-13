/* Complex values: two float32 or float64 items, the real part first;
   folded constants, including exact products and quotients, infinite and
   NaN parts, negative zeros and conversions. */
float _Complex f = 1.5f + 2.5f * (__extension__ 1.0if);
double _Complex d = __builtin_complex(-0.0, 1e300);
double _Complex inf = __builtin_complex(__builtin_inf(), -__builtin_inf());
float _Complex qnan = __builtin_complex(__builtin_nanf(""), 0.0f);
double _Complex prod = (1.0 + 2.0 * (__extension__ 1.0i)) * (3.0 + 4.0 * (__extension__ 1.0i));
double _Complex quot = (1.0 + 2.0 * (__extension__ 1.0i)) / (3.0 + 4.0 * (__extension__ 1.0i));
float _Complex fquot = 1.0f / (3.0f + 4.0f * (__extension__ 1.0if));
double _Complex over = (1e300 + 1e300 * (__extension__ 1.0i)) * (1e300 + 1e300 * (__extension__ 1.0i));
double _Complex zero = (0.0 - 1.0 * (__extension__ 1.0i)) * (0.0 + 0.0 * (__extension__ 1.0i));
double _Complex tiny = (1e-200 + 1e-200 * (__extension__ 1.0i)) * (1e-200 + 3e-200 * (__extension__ 1.0i));
double _Complex fromint = 7;
float _Complex narrow = (float _Complex)(0.1 + 0.2 * (__extension__ 1.0i));
double re = __real__ (5.0 + 6.0 * (__extension__ 1.0i));
double fromc = (2.0 + 3.0 * (__extension__ 1.0i));
_Bool tobool = (_Bool)(0.0 + 1.0 * (__extension__ 1.0i));
const double _Complex ro = 3.0;
struct S { char c; double _Complex z; float _Complex w[2]; } s = { 1, 2.0, { 3.0f, (__extension__ 4.0if) } };
double _Complex arr[3] = { 1.0, [2] = -(__extension__ 2.0i) };
double _Complex neg = -(0.0 + 0.0 * (__extension__ 1.0i));
double _Complex mix = 2.0 - (1.0 + 0.0 * (__extension__ 1.0i));
/* Address constants selected by a floating or complex condition. */
int ca, cb;
int *pc1 = (__extension__ 1.0i + __extension__ 2.0i) ? &ca : &cb;
int *pc2 = !(__extension__ 1.0i) ? &ca : &cb;
int *pc3 = (1.0 + 2.0) ? &ca : &cb;
int *pc4 = 0.0 * 2.0 ? &ca : (__builtin_complex(0.0, -0.0) ? &ca : &cb) + 1;
