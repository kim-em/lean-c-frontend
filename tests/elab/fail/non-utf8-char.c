/* expect: unsupported.non-utf8 at 4:10 count 1 */
/* A character constant with a byte that is not UTF-8 (lean-c-frontend#264):
   GCC gives it the value of the byte; it was read as U+FFFD. */
int c = 'é';
