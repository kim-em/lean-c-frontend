/* expect: asm.immediate */
/* `N` alone needs an integer constant from 0 to 255 as a signed value of
   the operand's type: (unsigned char)200 is -56 in that width (GCC:
   "impossible constraint in 'asm'"). */
void f(void) { __asm__ volatile("# %0" : : "N"((unsigned char)200)); }
