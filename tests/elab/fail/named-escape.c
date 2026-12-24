/* expect: unsupported.named-escape at 4:19 count 1 */
/* GCC 14's named universal characters are not supported: they need the
   names of Unicode (#600). */
const char s[] = "\N{LATIN SMALL LETTER E WITH ACUTE}";
