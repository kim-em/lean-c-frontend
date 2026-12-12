/* __int128 and unsigned __int128: constants at the 64- and 128-bit
   boundaries, conversions to and from the other arithmetic types, folded
   arithmetic, bit-fields, aggregates and mode(TI). */
#define UMAX (~(unsigned __int128)0)
#define BIG (((unsigned __int128)0x0123456789abcdefULL << 64) | 0xfedcba9876543210ULL)
__int128 zero;
__int128 one = 1;
__int128 minus_one = -1;
unsigned __int128 umax = UMAX;
unsigned __int128 wrap = -1;
__int128 imax = (__int128)(~(unsigned __int128)0 >> 1);
__int128 imin = -(__int128)(~(unsigned __int128)0 >> 1) - 1;
unsigned __int128 two64 = (unsigned __int128)1 << 64;
unsigned __int128 big = BIG;
__int128_t from_ll = -9223372036854775807LL - 1;
__uint128_t from_ull = 18446744073709551615ULL;
signed __int128 mul = (__int128)0x7fffffffffffffffLL * 0x7fffffffffffffffLL;
__int128 divq = -((__int128)1 << 100) / 7;
__int128 rem = -((__int128)1 << 100) % 7;
__int128 sar = -((__int128)1 << 100) >> 90;
unsigned __int128 shr = BIG >> 100;
unsigned __int128 bits = (BIG & 0xffff0000ffff0000ULL) ^ ((unsigned __int128)1 << 127);
long long narrowed = (long long)BIG;
int narrowed_int = (int)((__int128)1 << 64 | 7);
unsigned char narrowed_uc = (unsigned char)UMAX;
_Bool b = (unsigned __int128)1 << 100;
double d = (__int128)1 << 100;
double dneg = -((__int128)1 << 90) - 1;
float fmax = UMAX;
float fround = ((unsigned __int128)1 << 100) + ((unsigned __int128)1 << 76);
double dmax = UMAX;
__int128 from_double = 1e30;
unsigned __int128 from_float = 3.0e38f;
__int128 from_negative = -1.5e25;
int cmp = (unsigned __int128)-1 > (__int128)0;
int cmp2 = -1 < (unsigned __int128)0;
int cmp3 = (__int128)-1 < 0ULL;
int sz = sizeof(__int128) + _Alignof(unsigned __int128);
struct S { char c; __int128 a; unsigned __int128 b : 100; __int128 c2 : 28; } s = { 1, -2, ~(unsigned __int128)0, -3 };
union U { __int128 a; char b[16]; } u = { (__int128)1 << 120 };
__int128 arr[3] = { 1, -1, (__int128)1 << 64 };
const __int128 ro = 12345;
typedef int ti __attribute__((mode(TI)));
ti mode_ti = -5;
static unsigned __int128 internal = 77;
unsigned __int128 *use(void) { return &internal; }
void *ptr_from_wide = (void *)(((unsigned __int128)1 << 64) | 8);
void *ptr_from_negative = (void *)(__int128)-16;
char chars[10];
char *ptr_plus_wide = chars + (__int128)3;
char *ptr_index_wide = &chars[(unsigned __int128)2];
