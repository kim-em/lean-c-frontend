/* expect: unsupported.non-utf8 at 6:18 count 4 */
/* One error for each line of the preprocessed text with bytes that are not
   UTF-8 (lean-c-frontend#264): a comment or a splice between two such
   literals leaves them on two lines, as both preprocessors write them, so
   each is reported. */
const char *a = "é" /*
*/ , *b = "ÿ";
const char *c = "é\
", *d = "ÿ";
