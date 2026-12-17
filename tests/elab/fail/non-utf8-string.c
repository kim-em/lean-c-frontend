/* expect: unsupported.non-utf8 at 5:19 count 1 */
/* A string literal with bytes that are not UTF-8 (lean-c-frontend#264).
   GCC keeps them (sizeof s is 3); they were read as two U+FFFD, so that
   sizeof s was 7. They are refused, at the first such byte. */
const char s[] = "éÿ";
_Static_assert(sizeof s == 3, "the bytes are kept");
