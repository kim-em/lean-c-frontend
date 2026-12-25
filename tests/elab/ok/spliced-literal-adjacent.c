/* A source token right after a spliced string literal, with no white space
   between: the built-in preprocessor writes it on its own line, so that the
   text gives it its line, where GCC writes it, and the tokens next to it up
   to white space, on the literal's line (#628). */
const char *s = "ab\
cd";
const char *t = "ab\
cd";int x;
const char *u = "ab\
cd" ; int y;
int main(void) { return s[2] == 'c' && t[2] == 'c' && u[2] == 'c' && !x && !y ? 0 : 1; }
