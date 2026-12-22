/* expect: conv.incompatible-pointer count 2 */
/* Comparisons of pointers to character types of different signedness
   (`==`, `<`) stay errors (#418). GCC 14 warns
   (-Wcompare-distinct-pointer-types), and -pedantic-errors rejects them. */
int f(char *p, unsigned char *q) { return p == q; }
int g(signed char *p, unsigned char *q) { return p < q; }
