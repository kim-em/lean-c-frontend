/* expect: const.escape-out-of-range -std=c17 at 7:42 count 1 */
/* An escape out of range for a string literal's element type: at the token
   after the literal, where GCC 14 reports it (#634); here that token comes
   from the macro's replacement, so at the closing ')' of the invocation. */
#define FIRST(x) x[0]
#define ID(x) x
int main(void) { return FIRST(ID("\x100")); }
