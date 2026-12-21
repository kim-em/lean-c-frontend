/* expect: unsupported.attribute */
/* GCC 14 honours may_alias on an array type for some element accesses
   only (docs/AST.md, May-alias types). */
typedef double A[2] __attribute__((may_alias));
