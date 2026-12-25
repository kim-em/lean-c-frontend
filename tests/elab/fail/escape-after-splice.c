/* expect: lex.bad-escape at 6:8 count 1 */
/* `\x` without digits after a line splice in a string literal: at the
   token after the literal, on its own line, where GCC 14 reports it
   (#625). */
int main(void) { const char *s = "aaaa\
bbbb\x"; return 0; }
