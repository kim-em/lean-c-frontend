/* Explicit register variables in the JSON encoding (x86-64); the checker
   refuses the corrupted encodings of tests/json/run.sh (3), each of which
   breaks one rule: `u` is in no asm and has no initializer, `w` is an
   ordinary local whose address is taken, `m` is an ordinary local in an
   asm operand that is an expression, and `a` is a parameter in no asm. */
long f(long a) {
  register long u __asm__("r12");
  register long v __asm__("rdi") = a;
  long w = 2, m = 3;
  long *p = &w;
  long r, s;
  __asm__("lea 1(%1), %0" : "=r"(r) : "r"(v));
  __asm__("lea 1(%1), %0" : "=r"(s) : "r"(m + 1));
  return r + s + *p;
}
