/* expect: unsupported.alignof-expr at 8:32 */
/* A mask with 0 of a conditional whose discarded arm has the side effect:
   GCC 14 folds it away (`p + ((0 ? i++ : 0) & 0)` is 8), where it moves
   out that of `p + (i++ & 0)` (1); the frontend does not follow which arms
   GCC discards there (#555, Codex review). */
extern long *p;
extern int i;
unsigned long f(void) { return __alignof__(*(char *)(p + ((0 ? i++ : 0) & 0))); }
