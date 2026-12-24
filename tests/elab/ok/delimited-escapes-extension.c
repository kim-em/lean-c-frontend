/* lean-cfront: -std=c17 */ /* gcc-since: 14, emitc-needs-gcc: 14 */
/* GCC 14's delimited escapes are accepted under `__extension__` in the
   ISO dialects, as -pedantic-errors accepts them there (#600). */
const char s[] = __extension__ "\o{101}\x{42}\u{e9}";
char c = __extension__ '\x{7f}';
