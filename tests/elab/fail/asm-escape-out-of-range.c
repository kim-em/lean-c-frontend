/* expect: const.escape-out-of-range */
/* C11 6.4.4.4p9: an escape in an asm template must fit char. */
void f(void) { __asm__(".ascii \"\x141\""); }
