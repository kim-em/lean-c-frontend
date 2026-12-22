/* expect: decl.conflicting-types -std=c17 at 6:27 */
/* The same in another block, after a file-scope declaration without a
   prototype (#398). */
int f();
void a(void) { extern int f(int); }
void b(void) { extern int f(double); }
