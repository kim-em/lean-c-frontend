/* expect: unsupported.builtin */
/* __builtin_index calls the libc function index, whose symbol is the
   program's object `index`. GCC accepts this (and then calls the object),
   which the frontend rejects. */
int index;
char *f(const char *s) { return __builtin_index(s, 'a'); }
