/* expect: lex.bad-ucn at 5:11 count 1 */
/* GCC 14's delimited universal character name in a pp-number (GNU
   dialects only): one that designates a basic character is an error, as
   `1\u0041` is (C11 6.4.3p2, #626). */
#define X 1\u{41}
int main(void) { return 0; }
