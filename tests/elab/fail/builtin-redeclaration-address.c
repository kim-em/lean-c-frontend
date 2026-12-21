/* expect: unsupported.builtin-redeclaration */
/* A use other than a call (#477): GCC 14 takes the address of the C
   library's strlen, not of a function __builtin_strlen. */
unsigned long __builtin_strlen(const char *);
unsigned long (*p)(const char *) = __builtin_strlen;
