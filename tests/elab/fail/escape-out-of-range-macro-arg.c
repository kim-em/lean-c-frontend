/* expect: const.escape-out-of-range -std=c17 at 5:19 count 1 */
/* An escape out of range for the character constant's type, in a macro's
   argument: at the closing ')' of the invocation, as GCC 14 reports it (#634). */
#define ID(x) x
int c = ID('\x100');
int main(void) { return c; }
