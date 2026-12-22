/* lean-cfront: -std=c17 */
/* As gnu17.c (#379): strdup is no built-in function in C17. */
/* noreturn: strdup */
/* returning: abs */
__attribute__((noreturn)) char *strdup(const char *);
__attribute__((noreturn)) int abs(int);
