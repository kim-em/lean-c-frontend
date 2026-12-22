/* expect: decl.conflicting-types at 6:57 count 1 */
/* A statement expression in an ignored attribute's argument before a tag
   declares what it declares: `extern long x;` conflicts with an earlier
   `int x;`, as in GCC 14 (Codex review of #550). */
int x;
void k(void) { struct __attribute__((hot(({ extern long x; 1; })))) T *t; (void)t; }
