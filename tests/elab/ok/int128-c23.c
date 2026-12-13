/* lean-cfront: -std=c23. __int128 as the underlying type of an enumeration,
   and in typeof. */
/* needs: gcc13 */
__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;
#define TY(x) _Generic((x), long: 3, unsigned long: 4, i128: 7, u128: 8, default: 0)
enum fixed : u128 { FA = ~(u128)0, FB = 1 };
enum fixed_signed : i128 { SA = -((i128)1 << 100), SB };
static_assert(TY(FA) == 8 && TY(FB + 0) == 8 && sizeof(enum fixed) == 16);
static_assert(TY(SB) == 7 && SB == SA + 1 && _Alignof(enum fixed_signed) == 16);
static_assert(FA == ~(u128)0 && FA > 0xffffffffffffffffULL);
typeof(SA) e = SB;
typeof_unqual(const u128) u = FA;
static_assert(TY(e) == 7 && TY(u) == 8);
