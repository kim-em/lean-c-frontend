/* expect: decl.conflicting-types gcc=-Werror=builtin-declaration-mismatch */
/* A declaration of strlen after a call of __builtin_strlen must still have
   the builtin's type. */
unsigned long f(const char *s) { return __builtin_strlen(s); }
int strlen(const char *s) { (void)s; return 0; }
