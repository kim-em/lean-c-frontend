/* expect: conv.incompatible-pointer at 6:63 */
/* The second and third operands of `?:`, pointers to character types of
   different signedness (6.5.15p3), stay an error (#418), as in GCC 14,
   even where the result converts to either: the rule is for conversions
   as if by assignment only. */
unsigned char *f(int c, char *p, unsigned char *q) { return c ? p : q; }
