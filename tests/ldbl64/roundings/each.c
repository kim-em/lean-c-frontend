/* floorl, ceill, truncl and roundl on a binary64 long double (#230), each
   checked on its own against known results, on positive and negative
   fractions below, at and above one half, and the sign of a zero result:
   a swap of two roundings, or truncation done as floor, fails. GCC's own
   result is not the reference here (see roundl.c): the program exits 43
   when every check holds, and otherwise with the number of the first that
   fails. */
static volatile long double v[] = { 2.75L, -2.75L, 2.25L, -2.25L, 2.5L, -2.5L, 0.5L, -0.5L };
static const long double fl[] = { 2, -3, 2, -3, 2, -3, 0, -1 };
static const long double ce[] = { 3, -2, 3, -2, 3, -2, 1, -0.0L };
static const long double tr[] = { 2, -2, 2, -2, 2, -2, 0, -0.0L };
static const long double ro[] = { 3, -3, 2, -2, 3, -3, 1, -1 };

static int same(long double a, long double b) {
  return a == b && __builtin_copysignl(1.0L, a) == __builtin_copysignl(1.0L, b);
}

int main(void) {
  for (int i = 0; i < 8; i++) {
    long double x = v[i];
    if (!same(__builtin_floorl(x), fl[i])) return 1 + 4 * i;
    if (!same(__builtin_ceill(x), ce[i])) return 2 + 4 * i;
    if (!same(__builtin_truncl(x), tr[i])) return 3 + 4 * i;
    if (!same(__builtin_roundl(x), ro[i])) return 4 + 4 * i;
  }
  return 43;
}
