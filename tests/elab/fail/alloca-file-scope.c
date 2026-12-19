/* expect: init.not-constant */
/* A static initialiser cannot call __builtin_alloca (#365). */
char *p = __builtin_alloca(16);
