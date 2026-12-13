/* GCC's __int128 and unsigned __int128, with the __int128_t and __uint128_t
   names (PLAN.md, Accepted language): 16 bytes, aligned to 16, integer
   conversion rank above long long, in declarations, layouts, constant
   expressions, bit-fields and mode(TI). */
__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;
__extension__ typedef signed __int128 s128;
__extension__ typedef __int128_t i128t;
__extension__ typedef __uint128_t u128t;
__extension__ typedef __int128 unsigned u128b;
#define TY(x) _Generic((x), long long: 1, unsigned long long: 2, i128: 3, u128: 4, default: 0)
_Static_assert(sizeof(i128) == 16 && _Alignof(i128) == 16, "size and alignment");
_Static_assert(sizeof(u128) == 16 && _Alignof(u128t) == 16, "size and alignment");
_Static_assert(TY((s128)0) == 3 && TY((i128t)0) == 3, "signed spellings");
_Static_assert(TY((u128t)0) == 4 && TY((u128b)0) == 4, "unsigned spellings");
/* The usual arithmetic conversions: rank above long long. */
_Static_assert(TY((i128)1 + 1ULL) == 3 && TY(1ULL + (i128)1) == 3, "rank");
_Static_assert(TY((u128)1 + (i128)1) == 4 && TY((u128)1 + 1LL) == 4, "rank");
_Static_assert(TY((i128)1 << 1) == 3 && TY(-(u128)1) == 4, "operators");
/* Constant expressions fold at 128 bits. */
_Static_assert(((i128)1 << 100) / ((i128)1 << 98) == 4, "128-bit folding");
_Static_assert((u128)-1 > 0xffffffffffffffffULL && (u128)-1 / 3 % 2 == 1, "unsigned range");
_Static_assert((i128)(u128)-1 == -1 && (unsigned long long)((u128)1 << 64) == 0, "conversions");
/* mode(TI) is the 128-bit integer type of the declared signedness. */
typedef int ti __attribute__((mode(TI)));
typedef unsigned uti __attribute__((mode(TI)));
_Static_assert(TY((ti)0) == 3 && TY((uti)0) == 4, "mode(TI)");
struct s { char c; u128 n; i128 b : 100; u128 d : 128; };
_Static_assert(sizeof(struct s) == 64 && __builtin_offsetof(struct s, n) == 16, "layout");
extern i128 big;
i128 *pbig = &big;
u128 arr[3];
_Static_assert(sizeof arr == 48, "arrays");
