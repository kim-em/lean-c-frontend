/* expect: unsupported.alignof-expr */
/* The address of a subscript of a conditional with an arm that is a
   comma expression with side effects, or a compound assignment whose
   offset has them: GCC 14 and 11 give 1 (`&(c ? (i++, p) : q)[0]`, also
   with a constant condition), by a folding the frontend does not follow
   (#541). */
long x[2], *p = x, *q = x;
int i, c;
int f(void) { return __alignof__(*(char *)&(c ? (i++, p) : q)[0]); }
