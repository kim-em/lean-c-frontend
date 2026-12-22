/* expect: unsupported.builtin */
/* A static function whose symbol is a libc builtin's function (#372,
   #477): GCC 14 calls it at -O0 and the C library's strlen at -O2. */
static unsigned long mylen(const char *) __asm__("strlen");
static unsigned long mylen(const char *s) { return 97; }
unsigned long f(const char *p) { return __builtin_strlen(p) + mylen(p); }
