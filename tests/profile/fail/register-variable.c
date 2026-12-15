/* expect: profile.register-variable */
/* A local explicit register variable (GCC manual, Local Register
   Variables). */
long f(long x) {
  register long r __asm__("r10") = x;
  return r + 1;
}
