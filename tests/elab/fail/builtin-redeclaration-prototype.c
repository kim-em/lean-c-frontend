/* expect: unsupported.builtin-redeclaration at 7:41 */
/* A call of a builtin whose name a function with external linkage
   declares (#477): GCC 14 calls the builtin or the function depending on
   the declaration's type (int __builtin_strlen (const char *) calls the
   function, long __builtin_strlen (const char *) the builtin). */
unsigned long __builtin_strlen(const char *);
unsigned long f(const char *p) { return __builtin_strlen(p); }
