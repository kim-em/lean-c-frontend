/* expect: unsupported.may-alias-rvalue */
typedef double D __attribute__((may_alias));
D r(void);
void f(void) { __auto_type v = r(); (void)v; }
