/* x87 extended long double (x86_64-linux) in static data: literals
   (rounded directly from their exact values), the <float.h> limits,
   constants folded from arithmetic and conversions, NaNs and infinities,
   members of aggregates (with the 6 padding bytes of each 16), and arrays. */
#include <float.h>
long double l0 = 0.1L, l1 = -0.0L, l2 = 1e4932L, l3 = 1e-4950L, l4 = 0x1.fffffffffffffffep16383L;
long double l5 = 1.0000000000000000000542101086242752217L, l6 = 3.36210314311209350626e-4932L;
long double lim[] = { LDBL_MAX, LDBL_MIN, LDBL_TRUE_MIN, LDBL_EPSILON, -LDBL_MAX };
long double fold[] = { 1.0L / 3, 2.0L * 0.1L, 1e4000L * 1e-4000L, LDBL_MIN / 3, LDBL_MAX + LDBL_MAX,
                       1 + LDBL_EPSILON / 2, (long double)0.1, (long double)0.1f, 7 / 2.0L,
                       (long double)(double)0.1L, (long double)(float)(1.0L / 3) };
long double conv[] = { 9007199254740993LL, 18446744073709551615ULL, -9223372036854775807LL - 1,
                       (__int128)1 << 100, ((__int128)1 << 64) + 0x401, ~(unsigned __int128)0, 'a', 1 };
long double special[] = { __builtin_infl(), -__builtin_infl(), __builtin_huge_vall(), __builtin_nanl("") };
double d = 0.1L + 0.2L;
float f = 1.0L / 3;
int i = 2.75L * 4;
unsigned long long u = 1.844674407370955e19L;
__int128 big = 1e30L;
_Bool b = 0.5L;
struct S { char c; long double x; short s; long double y[2]; } s = { 'a', 2.5L, 7, { 1.0L / 7, -3 } };
struct S sa[2] = { [1] = { .x = 0.1L, .y = { [1] = 5 } } };
union U { long double x; unsigned char c[16]; } un = { 1.0L };
static const long double r = 1.5L;
const long double *pr = &r;
long double z;
