/* expect: unsupported.builtin */
/* The same for a definition with a long parameter, as wide as size_t, which
   GCC takes as its builtin's type too (#365). */
static char b[64];
char *alloca(long n) { return n <= 64 ? b : 0; }
