/* expect: init.string-paren -std=c23 at 5:74 */
/* A wide literal for a designated member, in a block-scope static
   object's initialiser (#349). */
typedef __WCHAR_TYPE__ wchar_t;
void f(void) { static struct { wchar_t m[3]; int k; } s = { .k = 1, .m = (L"ab") }; (void)s; }
