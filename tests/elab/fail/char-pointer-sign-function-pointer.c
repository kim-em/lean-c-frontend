/* expect: conv.incompatible-pointer count 2 */
/* Pointers to functions whose parameter or return types are pointers to
   character types of different signedness stay errors (#418), as in
   GCC 14. */
typedef void (*FU)(unsigned char *);
void h(char *);
char *k(void);
FU f(void) { return h; }
void g(void) { unsigned char *(*q)(void) = k; (void)q; }
