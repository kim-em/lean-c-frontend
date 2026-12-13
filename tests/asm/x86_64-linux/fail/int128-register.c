/* expect: unsupported.asm-operand */
__int128 f(__int128 x) { __asm__("" : "+r"(x)); return x; }
