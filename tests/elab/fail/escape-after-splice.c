/* expect: lex.bad-escape at 6:9 count 1 */
/* `\x` without digits after a line splice in a string literal: at the
   token after the literal, on its own line, where GCC 14 reports it
   (#625). (With no white space before that token, see the unit tests.) */
int main(void) { const char *s = "aaaa\
bbbb\x" ; return 0; }
