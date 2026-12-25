/* expect: lex.bad-escape at 7:11 count 1 */
/* A #if character constant from an invocation whose replacement invokes
   another: the escape is at the closing ')' read when the constant is
   produced, H's, where GCC 14 reports it, not at the later one (#642). */
#define ID(x) x
#define H(x) x + ID
#if H('\x')(1)
#endif
int main(void) { return 0; }
