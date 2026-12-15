/* expect: unsupported.asm-label */
int f(a) register int a __asm__("r10"); { return a; }
