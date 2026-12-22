/* expect: unsupported.alignof-expr at 7:32 */
/* An indirection through an assignment: GCC gives *(char *)(p = q) 8 and
   *(char *)(p = &x) 1, an address constant assigned; it folds &x + i - i
   to &x (1), which the frontend does not follow (#447). */
extern long *p, *q, x;
extern int i;
unsigned long f(void) { return __alignof__(*(char *)(p = &x + i - i)); }
