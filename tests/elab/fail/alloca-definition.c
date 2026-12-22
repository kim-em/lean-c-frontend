/* expect: unsupported.builtin */
/* In a GNU dialect, GCC compiles calls of alloca as its builtin at -O0 and
   as calls of this definition at -O2 (#365). */
void *alloca(unsigned long n) { static char b[64]; return n <= sizeof b ? b : 0; }
