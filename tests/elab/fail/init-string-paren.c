/* expect: init.string-paren -std=c17 at 5:13 */
/* A string literal in parentheses initialising a character array is an
   extension, an error in the ISO dialects, as with GCC 14's
   -pedantic-errors (#349). */
char a[3] = ("ab");
