/* expect-unsupported: alloca-large */
/* Larger than the interpreter allows (2^28 bytes), as for a variable length array (#365). */
int main(void) { volatile unsigned long n = 1ul << 30; char *p = __builtin_alloca(n); p[0] = 1; return p[0]; }
