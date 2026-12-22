/* expect: unsupported.non-utf8 at 4:6 count 1 */
/* An identifier with a byte that is not UTF-8 (lean-c-frontend#264): GCC
   rejects the stray byte; it was read as U+FFFD, part of the identifier. */
int aéb = 1;
