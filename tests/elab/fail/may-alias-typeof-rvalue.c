/* expect: unsupported.may-alias-rvalue */
/* GCC 14 gives d + d no may_alias type, but l + 1 the may_alias long for
   `L l`: arithmetic on a may_alias value is not modelled. */
typedef double D __attribute__((may_alias));
D d;
__typeof__(d + d) e;
