/* expect: unsupported.builtin */
/* A static function of a libc builtin's C name, in scope at the call
   (#372, #477): GCC 14 calls it at -O0 and the C library's strlen at
   -O2. */
static unsigned long strlen(const char *s) { return 97; }
unsigned long f(const char *p) { return __builtin_strlen(p); }
