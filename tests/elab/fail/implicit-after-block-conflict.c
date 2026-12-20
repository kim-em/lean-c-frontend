/* expect: decl.conflicting-types -fpermissive gcc=-fpermissive at 6:5 */
/* After the implicit declaration, the function keeps the block's
   prototype in its type (#398). */
void f(void) { extern int h(int); }
int g(void) { return h(1); }
int h(double);
