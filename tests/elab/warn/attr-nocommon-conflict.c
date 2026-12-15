/* expect: attr.ignored */
/* gcc: ignoring attribute 'common' because it conflicts with attribute 'nocommon' */
/* `nocommon` on an earlier declaration: GCC ignores a later `common`, so
   the object is an ordinary definition. */
int x __attribute__((nocommon));
int x __attribute__((common));
