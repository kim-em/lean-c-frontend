/* expect: const.escape-out-of-range -std=gnu17 at 4:27 */
/* After __extension__, a file-scope asm's out-of-range escape is at the
   token after the template, as without it, where GCC 14 reports it (#634). */
__extension__ asm ("\x123");
