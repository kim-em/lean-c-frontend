/* expect: asm.immediate */
/* The address of a weak symbol the unit does not define may be null, so a
   condition on it is not a constant immediate (GCC: "impossible
   constraint in 'asm'"). */
extern int w __attribute__((weak));
int a, b;
void f(void) { __asm__ volatile("# %c0" : : "i"(&w ? &a : &b)); }
