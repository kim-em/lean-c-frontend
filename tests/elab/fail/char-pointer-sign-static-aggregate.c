/* expect: init.not-constant at 7:44 */
/* A static initialiser accepted with conv.char-pointer-sign (#418) is
   still checked as a constant expression (6.7.9p4), in an aggregate
   subobject too. GCC 14 warns (-Wpointer-sign) and rejects it. */
struct S { int n; unsigned char *p; };
char buf[4];
void f(char *p) { static struct S s = { 1, p }; (void)s; (void)buf; }
