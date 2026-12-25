/* expect: unsupported.named-escape at 5:55 count 1 */
/* GCC 14's named universal characters are not supported: they need the
   names of Unicode (#600). At the token after the string, where GCC 14
   reports its diagnostics about escapes (#625). */
const char s[] = "\N{LATIN SMALL LETTER E WITH ACUTE}";
