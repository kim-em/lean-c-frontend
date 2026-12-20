/* lean-cfront: -std=gnu17 */
/* References to a function declared `()` before its `(void)` definition
   (#438): they see the `()` type (C11 6.2.7p4), the definition gives the
   function the composite, its prototype, and GCC 14 accepts the calls
   with arguments, undefined only if they run. --emit=c declares the
   function with its prototype before every use, so it prints each such
   reference through a cast to the pointer to the type the reference has,
   `((void (*)())f)(3)` and `p = ((void (*)())f);`, which elaborates to the
   same calls and conversions, and prints the same again (tests/emitc).
   Without the cast, the call is refused (`expr.call-args`), and the
   conversion of the decay to `void (*)()` is added by the elaboration of
   the output and printed as a cast the next time. */
void f();
void (*gp)() = f;
void (*gq)() = &f;
void h(void) {
  f(3);
  f();
  (f)(3);
  (*f)(4, 5.0);
  (&f)(6);
  void (*p)() = f;
  p(3);
  void (*q)(void) = f;
  q();
  __typeof__(f) *r = &f;
  r(7);
}
int same(void) { return gp == f && gq == &f; }
void f(void) {}
/* After the definition the references have the prototype. */
void k(void) { void (*p)(void) = f; p(); f(); }
/* A prototype whose parameter type the definition completes: the
   references before it have `int (*)[]`, the function `int (*)[3]`. */
int g(int (*)[]);
int (*gr)(int (*)[]) = g;
int callg(void) { int (*p)(int (*)[]) = g; return p(0) + g(0) + (&g)(0); }
int g(int (*a)[3]) { return a != 0; }
