/* lean-cfront: -std=c23 */
/* needs: gcc13 */
/* The size of __builtin_memcpy as a folded constant converted to size_t:
   a constexpr bit-field member (of GCC's 3-bit type) and a constexpr
   __int128 (#168). */
__extension__ typedef __int128 i128;
struct s { unsigned x : 3; };
constexpr struct s n = { 5 };
constexpr i128 big = 7;
void f(void *d, const void *src) {
  __builtin_memcpy(d, src, n.x);
  __builtin_memcpy(d, src, big);
  __builtin_memcpy(d, src, (i128)3);
}
