/* expect: unsupported.builtin-redeclaration */
/* Also in a system header, which GCC 14 treats alike (#477). */
# 1 "vendor.h" 1 3
void *__builtin_memcpy(void *d, const void *s, unsigned long n) { return d; }
# 6 "builtin-redeclaration-sysheader.c" 2
int f(void) { char a = 1, b = 0; __builtin_memcpy(&b, &a, 1); return b; }
