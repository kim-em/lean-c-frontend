/* __builtin_roundl and the other roundings on a binary64 long double
   (#230). GCC lowers __builtin_roundl to a call of the C library's roundl,
   which on x86-64 glibc takes the x87 format whatever -mlong-double-64
   says, so GCC's own result is wrong here (2): --emit=c prints the double
   form, whose result is the interpreter's (3), and calls no rounding
   function of the C library. */
static volatile long double x = 2.75L;

int main(void) {
  long double r = __builtin_roundl(x) + __builtin_floorl(x) + __builtin_ceill(x) +
                  __builtin_truncl(x) + __builtin_rintl(x);
  return (int)__builtin_roundl(x) * 10 + (int)r;
}
