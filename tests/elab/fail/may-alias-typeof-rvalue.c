/* expect: unsupported.may-alias-rvalue */
/* GCC 14 gives (0, d) the type D, may_alias, which the type of an rvalue
   does not record. */
typedef double D __attribute__((may_alias));
D d;
__typeof__((0, d)) e;
