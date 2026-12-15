/* expect: decl.conflicting-types gcc=-Werror=builtin-declaration-mismatch */
/* __builtin_strlen calls the libc function strlen, which the program
   declares with another type (GCC warns: "conflicting types for built-in
   function 'strlen'"). */
int strlen(int);
unsigned long f(const char *s) { return __builtin_strlen(s); }
