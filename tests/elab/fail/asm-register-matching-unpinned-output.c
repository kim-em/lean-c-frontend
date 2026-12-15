/* expect: unsupported.asm-register-operand */
/* The matching input is in r13, but GCC may put the output, so the input, in another register. */
long f(long x) { register long in __asm__("r13") = x; long out; __asm__("incq %0" : "=r"(out) : "0"(in)); return out; }
