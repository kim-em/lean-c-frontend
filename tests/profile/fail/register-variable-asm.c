/* expect: profile.register-variable at 5:17 count 1 */
/* A local explicit register variable as an operand of an asm statement:
   one error, at the declaration. */
long f(long x) {
  register long r __asm__("r10") = x;
  __asm__ volatile("" : "+r"(r));
  return r;
}
