/* expect: expr.call-args -std=c17 */
/* The composite type of an object's declarations, which a call through
   it after their blocks have ended has (#398): fp has a prototype. */
void a(void) { extern int (*fp)(int); }
void b(void) { extern int (*fp)(); }
int k(void) { return fp(1, 2); }
