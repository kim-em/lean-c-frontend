/* expect: decl.implicit-function -fpermissive */
/* gcc: 8:22: warning: implicit declaration of function .h. */
/* After an implicit declaration of h, a block-scope declaration of it with
   a prototype is the latest, so the call of h in c is an implicit
   declaration again (GCC 14 warns twice), without the prototype (#398). */
void a(void) { { h(1); } }
void b(void) { extern int h(char *); }
int c(void) { return h(1, 2); }
