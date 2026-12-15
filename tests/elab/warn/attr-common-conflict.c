/* expect: attr.ignored */
/* gcc: ignoring attribute 'nocommon' because it conflicts with attribute 'common' */
/* `common` then `nocommon`: GCC ignores the second. */
int x __attribute__((common, nocommon));
