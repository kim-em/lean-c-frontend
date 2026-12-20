/* expect: unsupported.alignof-expr at 6:33 */
/* An indirection through a conditional: GCC gives *(char *)(c ? p : 0) 1
   and *(char *)(c ? p : p) 8 (it folds the second to p, a long *), and
   *(char *)(1 ? (void *)p : 0) 8; the frontend does not follow it (#356). */
long *p;
unsigned long f(int c) { return __alignof__(*(char *)(c ? p : 0)); }
