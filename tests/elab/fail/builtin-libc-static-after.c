/* expect: unsupported.builtin */
/* A static declaration of the library function a builtin called earlier:
   GCC 14 calls the static function at -O0 and the library's at -O2 (#389). */
unsigned long f(const char *p) { return __builtin_strlen(p); }
static unsigned long strlen(const char *p) { return p[0] != 0; }
