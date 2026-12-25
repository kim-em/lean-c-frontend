/* A source token right after a spliced string literal, with no white space
   between: the built-in preprocessor writes it on its own line, so that the
   text gives it its line, where GCC writes it on the literal's line (#628). */
const char *s = "ab\
cd";
int main(void) { return s[2] == 'c' ? 0 : 1; }
