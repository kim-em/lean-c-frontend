/* expect: attr.bad-argument */
/* `common` takes no arguments (GCC: "wrong number of arguments specified
   for 'common' attribute"). */
int x __attribute__((common(1)));
