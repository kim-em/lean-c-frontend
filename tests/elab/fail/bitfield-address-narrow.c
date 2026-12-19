/* expect: init.not-constant */
/* An address in a bit-field narrower than a pointer: not computable at
   load time, as GCC says. */
int x;
struct S { unsigned long b : 32; };
struct S s = { (unsigned long)&x };
