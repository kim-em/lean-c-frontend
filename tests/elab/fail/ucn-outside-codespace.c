/* expect: lex.bad-ucn count 1 */
/* A universal character name above U+10FFFF in a literal. GCC 14 accepts it
   in the GNU dialects with a warning ("outside the UCS codespace", an error
   with -pedantic-errors), which is not among the frontend's warnings: it is
   refused (docs/DIALECTS.md, *Escape sequences*; #628). U+10FFFF is
   accepted (tests/elab/ok/ucn-codespace-end.c). */
const char *s = "\U00110000";
int main(void) { return 0; }
