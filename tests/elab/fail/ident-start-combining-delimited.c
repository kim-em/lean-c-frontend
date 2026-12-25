/* expect: lex.bad-ident-start at 4:22 count 2 */
/* A combining mark first in an identifier, as GCC 14's delimited universal
   character name (GNU dialects), as `\u0301` (#626). */
int main(void) { int \u{301} = 7; return \u{301}; }
