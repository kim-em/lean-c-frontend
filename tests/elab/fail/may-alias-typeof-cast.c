/* expect: unsupported.may-alias-rvalue */
/* The cast gives a may_alias value; the sum's type is not modelled. */
__typeof__((double __attribute__((may_alias))) 1 + 1.0) e;
