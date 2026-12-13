/* expect: unsupported.complex */
/* A complex compound assignment to an atomic real object (an atomic
   read-modify-write storing the real part) is not supported yet (STATUS.md). */
_Atomic double x = 1.0;
void f(void) { x += __builtin_complex(0.0, 2.0); }
