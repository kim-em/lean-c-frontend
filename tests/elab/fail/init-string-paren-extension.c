/* expect: init.string-paren -std=c17 at 6:13 */
/* An `__extension__` that the initialiser begins with does not make the
   parentheses an exception, as in GCC 14, which diagnoses them once the
   initialiser is read (#349); one before the declaration does
   (tests/elab/ok/init-string-paren-extension.c). */
char a[3] = __extension__ ("cd");
