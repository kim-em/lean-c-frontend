/* gcc-since: 14, emitc-needs-gcc: 14 */
/* GCC 14's delimited escapes (#600), `\o{...}`, `\x{...}` and `\u{...}`,
   in every dialect, and in the GNU dialects a delimited universal
   character name in an identifier, the same identifier as with `\u00e9`
   (a local, so that no symbol has a name that is not ASCII).
   (`__extension__` only for GCC's -pedantic-errors.) */
const char s[] = __extension__ "\o{101}\x{42}\x{0043}\u{e9}\u{24}";
char c = __extension__ '\o{12}';
int w = __extension__ L'\x{1234}';
unsigned int u = __extension__ U'\u{1F600}';
int f(void) {
  __extension__ int a\u{e9} = 1;
  int *p = &aé;
  int *q = &a\u00e9;
  return *p + *q;
}
