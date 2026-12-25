/* The last character of the UCS codespace, U+10FFFF, in a literal, and
   identifiers with characters at the ends of C11 Annex D.1's ranges
   (tests/elab/fail/ucn-outside-codespace.c, tests/elab/fail/ident-ucn-annex-d.c;
   #628). */
static const char s[] = "\U0010FFFF";
int a\u00a8 = 1, a\u00ff = 2, a\U000EFFFD = 3, a\u0024 = 4;
int main(void) { return s[0] == (char)0xF4 && a\u00a8 + a\u00ff + a\U000EFFFD + a\u0024 == 10 ? 0 : 1; }
