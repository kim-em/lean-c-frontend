/* expect: attr.ignored */
/* gcc: frobnicate. attribute directive ignored */
int f(int x __attribute__((frobnicate)));
