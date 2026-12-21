/* expect: unsupported.builtin */
/* A static function of a libc builtin's C name with an assembler label
   (#372): GCC 14 calls the C library's strlen. */
static unsigned long strlen(const char *) __asm__("mystrlen");
static unsigned long strlen(const char *s) { return 97; }
unsigned long f(const char *p) { return __builtin_strlen(p); }
