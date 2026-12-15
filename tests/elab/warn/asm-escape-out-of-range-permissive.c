/* expect: const.escape-out-of-range -fpermissive */
/* gcc: hex escape sequence out of range */
/* With -fpermissive, the asm template keeps the low byte, "A" (#78). */
void f(void) { __asm__(".ascii \"\x141\""); }
