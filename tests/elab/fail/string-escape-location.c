/* expect: const.escape-out-of-range at 3:12 */
/* The diagnostic is at the string literal. */
char s[] = "\x123";
