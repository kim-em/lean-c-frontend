/* expect: const.escape-out-of-range at 3:19 */
/* The diagnostic is at the token after the string literal, where GCC 14 reports it (#634). */
char s[] = "\x123";
