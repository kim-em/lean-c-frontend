/* expect: attr.ignored */
/* gcc: ignoring attribute 'nocommon' because it conflicts with attribute 'common' */
/* `nocommon` in the specifiers, `common` after the declarator: GCC takes
   the declarator's attributes first, so `x` is a common symbol. */
__attribute__((nocommon)) int x __attribute__((common));
